namespace V2Transport

def poly1305P : Nat := (1 <<< 130) - 5

def poly1305ClampMask : Nat := 0x0ffffffc0ffffffc0ffffffc0fffffff

def ofBytesLE (b : ByteArray) (off len : Nat) : Nat := Id.run do
  let mut acc : Nat := 0
  for i in [0:len] do
    acc := acc + ((b.get! (off + i)).toNat <<< (8 * i))
  return acc

def toBytesLE16 (v : Nat) : ByteArray :=
  let push1 (b : ByteArray) (k : Nat) : ByteArray := b.push (UInt8.ofNat ((v >>> (8 * k)) &&& 0xff))
  let b0 := push1 (push1 (push1 (push1 ByteArray.empty 0) 1) 2) 3
  let b1 := push1 (push1 (push1 (push1 b0 4) 5) 6) 7
  let b2 := push1 (push1 (push1 (push1 b1 8) 9) 10) 11
  push1 (push1 (push1 (push1 b2 12) 13) 14) 15

def poly1305Clamp (rRaw : Nat) : Nat :=
  rRaw &&& poly1305ClampMask

def poly1305Loop (r : Nat) (msg : ByteArray) (off acc : Nat) : Nat :=
  if off < msg.size then
    let rem := msg.size - off
    let take := min 16 rem
    let blockNum := ofBytesLE msg off take + (1 <<< (8 * take))
    let acc' := ((acc + blockNum) * r) % poly1305P
    poly1305Loop r msg (off + take) acc'
  else
    acc
termination_by msg.size - off

def poly1305 (key msg : ByteArray) : ByteArray :=
  let r := poly1305Clamp (ofBytesLE key 0 16)
  let s := ofBytesLE key 16 16
  let a := poly1305Loop r msg 0 0
  toBytesLE16 ((a + s) % (1 <<< 128))

theorem toBytesLE16_size (v : Nat) : (toBytesLE16 v).size = 16 := by
  simp [toBytesLE16, ByteArray.size_push]

theorem poly1305_size (key msg : ByteArray) : (poly1305 key msg).size = 16 :=
  toBytesLE16_size _

theorem poly1305Clamp_le (rRaw : Nat) : poly1305Clamp rRaw ≤ poly1305ClampMask := by
  unfold poly1305Clamp
  exact Nat.and_le_right

theorem poly1305P_pos : 0 < poly1305P := by
  decide

end V2Transport
