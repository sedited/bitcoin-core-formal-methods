namespace StdSort

variable {α : Type} [Inhabited α]

def S_THRESHOLD : Nat := 16

def lg (n : Nat) : Nat := Nat.log2 n

def moveMedianToFirst (cmp : α → α → Bool) (v : Array α) (result a b c : Nat) : Array α :=
  if cmp v[a]! v[b]! then
    if cmp v[b]! v[c]! then v.swapIfInBounds result b
    else if cmp v[a]! v[c]! then v.swapIfInBounds result c
    else v.swapIfInBounds result a
  else if cmp v[a]! v[c]! then v.swapIfInBounds result a
  else if cmp v[b]! v[c]! then v.swapIfInBounds result c
  else v.swapIfInBounds result b

def advance (cmp : α → α → Bool) (v : Array α) (pivot : Nat) : Nat → Nat → Nat
  | 0, i => i
  | fuel + 1, i => if cmp v[i]! v[pivot]! then advance cmp v pivot fuel (i + 1) else i

def retreat (cmp : α → α → Bool) (v : Array α) (pivot : Nat) : Nat → Nat → Nat
  | 0, i => i
  | fuel + 1, i => if cmp v[pivot]! v[i]! then retreat cmp v pivot fuel (i - 1) else i

def unguardedPartition (cmp : α → α → Bool) (n : Nat) :
    Nat → Array α → Nat → Nat → Nat → Array α × Nat
  | 0, v, first, _, _ => (v, first)
  | fuel + 1, v, first, last, pivot =>
    let first := advance cmp v pivot n first
    let last := retreat cmp v pivot n (last - 1)
    if first < last then
      unguardedPartition cmp n fuel (v.swapIfInBounds first last) (first + 1) last pivot
    else
      (v, first)

def unguardedPartitionPivot (cmp : α → α → Bool) (n : Nat) (v : Array α) (first last : Nat) :
    Array α × Nat :=
  let mid := first + (last - first) / 2
  let v := moveMedianToFirst cmp v first (first + 1) mid (last - 1)
  unguardedPartition cmp n n v (first + 1) last first

def pushHeap (cmp : α → α → Bool) (base : Nat) (top : Nat) (value : α) :
    Nat → Array α → Nat → Array α
  | 0, v, hole => v.setIfInBounds (base + hole) value
  | fuel + 1, v, hole =>
    let parent := (hole - 1) / 2
    if hole > top && cmp v[base + parent]! value then
      pushHeap cmp base top value fuel (v.setIfInBounds (base + hole) v[base + parent]!) parent
    else
      v.setIfInBounds (base + hole) value

def adjustDown (cmp : α → α → Bool) (base len : Nat) : Nat → Array α → Nat → Nat → Array α × Nat × Nat
  | 0, v, hole, second => (v, hole, second)
  | fuel + 1, v, hole, second =>
    if second < (len - 1) / 2 then
      let second := 2 * (second + 1)
      let second := if cmp v[base + second]! v[base + (second - 1)]! then second - 1 else second
      adjustDown cmp base len fuel (v.setIfInBounds (base + hole) v[base + second]!) second second
    else
      (v, hole, second)

def adjustHeap (cmp : α → α → Bool) (n : Nat) (v : Array α) (base hole len : Nat) (value : α) :
    Array α :=
  let top := hole
  let (v, hole, second) := adjustDown cmp base len n v hole hole
  let (v, hole) :=
    if len % 2 == 0 && second == (len - 2) / 2 then
      let second := 2 * (second + 1)
      (v.setIfInBounds (base + hole) v[base + (second - 1)]!, second - 1)
    else
      (v, hole)
  pushHeap cmp base top value n v hole

def popHeap (cmp : α → α → Bool) (n : Nat) (v : Array α) (first last result : Nat) : Array α :=
  let value := v[result]!
  let v := v.setIfInBounds result v[first]!
  adjustHeap cmp n v first 0 (last - first) value

def makeHeapLoop (cmp : α → α → Bool) (n : Nat) (first len : Nat) : Nat → Array α → Nat → Array α
  | 0, v, _ => v
  | fuel + 1, v, parent =>
    let v := adjustHeap cmp n v first parent len v[first + parent]!
    if parent == 0 then v else makeHeapLoop cmp n first len fuel v (parent - 1)

def makeHeap (cmp : α → α → Bool) (n : Nat) (v : Array α) (first last : Nat) : Array α :=
  if last - first < 2 then v
  else makeHeapLoop cmp n first (last - first) n v ((last - first - 2) / 2)

def sortHeapLoop (cmp : α → α → Bool) (n : Nat) (first : Nat) : Nat → Array α → Nat → Array α
  | 0, v, _ => v
  | fuel + 1, v, last =>
    if last - first > 1 then
      sortHeapLoop cmp n first fuel (popHeap cmp n v first (last - 1) (last - 1)) (last - 1)
    else v

def partialSortAll (cmp : α → α → Bool) (n : Nat) (v : Array α) (first last : Nat) : Array α :=
  sortHeapLoop cmp n first n (makeHeap cmp n v first last) last

def introsortLoop (cmp : α → α → Bool) (n : Nat) : Nat → Array α → Nat → Nat → Nat → Array α
  | 0, v, _, _, _ => v
  | fuel + 1, v, first, last, depth =>
    if last - first > S_THRESHOLD then
      if depth == 0 then
        partialSortAll cmp n v first last
      else
        let (v, cut) := unguardedPartitionPivot cmp n v first last
        let v := introsortLoop cmp n fuel v cut last (depth - 1)
        introsortLoop cmp n fuel v first cut (depth - 1)
    else v

def unguardedLinearInsertLoop (cmp : α → α → Bool) (value : α) : Nat → Array α → Nat → Array α
  | 0, v, last => v.setIfInBounds last value
  | fuel + 1, v, last =>
    if cmp value v[last - 1]! then
      unguardedLinearInsertLoop cmp value fuel (v.setIfInBounds last v[last - 1]!) (last - 1)
    else
      v.setIfInBounds last value

def unguardedLinearInsert (cmp : α → α → Bool) (n : Nat) (v : Array α) (last : Nat) : Array α :=
  unguardedLinearInsertLoop cmp v[last]! n v last

def moveBackward (v : Array α) (first : Nat) : Nat → Array α → Nat → Array α
  | 0, w, _ => w
  | fuel + 1, w, i => if i > first then moveBackward v first fuel (w.setIfInBounds i w[i - 1]!) (i - 1) else w

def insertionSortLoop (cmp : α → α → Bool) (n : Nat) (first last : Nat) : Nat → Array α → Nat → Array α
  | 0, v, _ => v
  | fuel + 1, v, i =>
    if i < last then
      let v :=
        if cmp v[i]! v[first]! then
          let value := v[i]!
          (moveBackward v first n v i).setIfInBounds first value
        else
          unguardedLinearInsert cmp n v i
      insertionSortLoop cmp n first last fuel v (i + 1)
    else v

def insertionSort (cmp : α → α → Bool) (n : Nat) (v : Array α) (first last : Nat) : Array α :=
  if first == last then v else insertionSortLoop cmp n first last n v (first + 1)

def unguardedInsertionSortLoop (cmp : α → α → Bool) (n : Nat) (last : Nat) : Nat → Array α → Nat → Array α
  | 0, v, _ => v
  | fuel + 1, v, i =>
    if i < last then unguardedInsertionSortLoop cmp n last fuel (unguardedLinearInsert cmp n v i) (i + 1)
    else v

def finalInsertionSort (cmp : α → α → Bool) (n : Nat) (v : Array α) (first last : Nat) : Array α :=
  if last - first > S_THRESHOLD then
    let v := insertionSort cmp n v first (first + S_THRESHOLD)
    unguardedInsertionSortLoop cmp n last n v (first + S_THRESHOLD)
  else
    insertionSort cmp n v first last

def sort (cmp : α → α → Bool) (xs : List α) : List α :=
  let v := xs.toArray
  let n := v.size
  if n == 0 then []
  else
    let v := introsortLoop cmp (n + 1) (n + 1) v 0 n (2 * lg n)
    (finalInsertionSort cmp (n + 1) v 0 n).toList

end StdSort
