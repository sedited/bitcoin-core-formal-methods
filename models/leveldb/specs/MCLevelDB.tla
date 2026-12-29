------------------------------ MODULE MCLevelDB ------------------------------
EXTENDS LevelDB

W(b) == <<<<"enq", b>>, <<"lead">>, <<"fin">>, <<"end">>>>
G(b0, b1, b2) == <<<<"enq", b0>>, <<"lead">>, <<"enq", b1>>, <<"enq", b2>>, <<"fin">>, <<"lead">>, <<"fin">>,
                   <<"end">>>>
BG == <<<<"bg">>, <<"end">>>>
CF == <<<<"force">>, <<"bg">>, <<"maj">>, <<"end">>>>

SNone == <<>>
SSwitch == W(1) \o W(2)
SBg == W(1) \o W(2) \o BG \o W(3)
SGroup == G(1, 2, 3) \o W(4)
SCompact == W(1) \o W(2) \o BG \o CF \o W(3)
SCore1 == W(1) \o W(2) \o W(3) \o W(4)
SCore2 == W(1) \o W(2) \o W(3) \o W(4) \o BG \o W(5)
KNone == [b \in 1..NB |-> ""]
KCore1 == <<"P", "M", "", "F">>
KCore2 == <<"P", "M", "", "", "F">>
KCore3 == <<"P", "M", "", "", "", "", "F">>
SCore3 == W(1) \o W(2) \o W(3) \o W(4) \o BG \o W(5) \o W(6) \o BG \o W(7)
=============================================================================
