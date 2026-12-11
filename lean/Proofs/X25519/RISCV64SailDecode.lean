import Proofs.X25519.LinkedLayout

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 8192
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

open Crypto.X25519.Ladder.RISCV64 (decodeChunk instructions)

private abbrev projectInstruction := Crypto.X25519.Invert.RISCV64.instruction

private abbrev At (s : RegisterMachine) (idx : Nat) :=
  ChunkImageDecodeAt projectInstruction decodeChunk instructions s idx

private theorem agrees0 (s : RegisterMachine) (profile : DecodeProfile s) : At s 0 := by
  sail_decode32 (0xd9010113#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 0)

private theorem agrees1 (s : RegisterMachine) (profile : DecodeProfile s) : At s 1 := by
  sail_decode32 (0x20113023#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 1)

private theorem agrees2 (s : RegisterMachine) (profile : DecodeProfile s) : At s 2 := by
  sail_decode32 (0x20813423#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 2)

private theorem agrees3 (s : RegisterMachine) (profile : DecodeProfile s) : At s 3 := by
  sail_decode32 (0x20913823#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 3)

private theorem agrees4 (s : RegisterMachine) (profile : DecodeProfile s) : At s 4 := by
  sail_decode32 (0x21213c23#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 4)

private theorem agrees5 (s : RegisterMachine) (profile : DecodeProfile s) : At s 5 := by
  sail_decode32 (0x23313023#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 5)

private theorem agrees6 (s : RegisterMachine) (profile : DecodeProfile s) : At s 6 := by
  sail_decode32 (0x23413423#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 6)

private theorem agrees7 (s : RegisterMachine) (profile : DecodeProfile s) : At s 7 := by
  sail_decode32 (0x23513823#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 7)

private theorem agrees8 (s : RegisterMachine) (profile : DecodeProfile s) : At s 8 := by
  sail_decode32 (0x23613c23#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 8)

private theorem agrees9 (s : RegisterMachine) (profile : DecodeProfile s) : At s 9 := by
  sail_decode32 (0x25713023#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 9)

private theorem agrees10 (s : RegisterMachine) (profile : DecodeProfile s) : At s 10 := by
  sail_decode32 (0x25813423#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 10)

private theorem agrees11 (s : RegisterMachine) (profile : DecodeProfile s) : At s 11 := by
  sail_decode32 (0x25913823#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 11)

private theorem agrees12 (s : RegisterMachine) (profile : DecodeProfile s) : At s 12 := by
  sail_decode32 (0x25a13c23#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 12)

private theorem agrees13 (s : RegisterMachine) (profile : DecodeProfile s) : At s 13 := by
  sail_decode32 (0x27b13023#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 13)

private theorem agrees14 (s : RegisterMachine) (profile : DecodeProfile s) : At s 14 := by
  sail_decode16 (0x8932#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 14)

private theorem agrees15 (s : RegisterMachine) (profile : DecodeProfile s) : At s 15 := by
  sail_decode32 (0x00053283#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 15)

private theorem agrees16 (s : RegisterMachine) (profile : DecodeProfile s) : At s 16 := by
  sail_decode32 (0xff82f293#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 16)

private theorem agrees17 (s : RegisterMachine) (profile : DecodeProfile s) : At s 17 := by
  sail_decode16 (0xe016#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 17)

private theorem agrees18 (s : RegisterMachine) (profile : DecodeProfile s) : At s 18 := by
  sail_decode32 (0x00853283#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 18)

private theorem agrees19 (s : RegisterMachine) (profile : DecodeProfile s) : At s 19 := by
  sail_decode16 (0xe416#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 19)

private theorem agrees20 (s : RegisterMachine) (profile : DecodeProfile s) : At s 20 := by
  sail_decode32 (0x01053283#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 20)

private theorem agrees21 (s : RegisterMachine) (profile : DecodeProfile s) : At s 21 := by
  sail_decode16 (0xe816#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 21)

private theorem agrees22 (s : RegisterMachine) (profile : DecodeProfile s) : At s 22 := by
  sail_decode32 (0x01853283#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 22)

private theorem agrees23 (s : RegisterMachine) (profile : DecodeProfile s) : At s 23 := by
  sail_decode16 (0x0286#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 23)

private theorem agrees24 (s : RegisterMachine) (profile : DecodeProfile s) : At s 24 := by
  sail_decode32 (0x0012d293#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 24)

private theorem agrees25 (s : RegisterMachine) (profile : DecodeProfile s) : At s 25 := by
  sail_decode16 (0x4305#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 25)

private theorem agrees26 (s : RegisterMachine) (profile : DecodeProfile s) : At s 26 := by
  sail_decode16 (0x137a#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 26)

private theorem agrees27 (s : RegisterMachine) (profile : DecodeProfile s) : At s 27 := by
  sail_decode32 (0x0062e2b3#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 27)

private theorem agrees28 (s : RegisterMachine) (profile : DecodeProfile s) : At s 28 := by
  sail_decode16 (0xec16#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 28)

private theorem agrees29 (s : RegisterMachine) (profile : DecodeProfile s) : At s 29 := by
  sail_decode32 (0x0005b283#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 29)

private theorem agrees30 (s : RegisterMachine) (profile : DecodeProfile s) : At s 30 := by
  sail_decode16 (0xf016#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 30)

private theorem agrees31 (s : RegisterMachine) (profile : DecodeProfile s) : At s 31 := by
  sail_decode16 (0xe116#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 31)

private theorem agrees32 (s : RegisterMachine) (profile : DecodeProfile s) : At s 32 := by
  sail_decode32 (0x0085b283#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 32)

private theorem agrees33 (s : RegisterMachine) (profile : DecodeProfile s) : At s 33 := by
  sail_decode16 (0xf416#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 33)

private theorem agrees34 (s : RegisterMachine) (profile : DecodeProfile s) : At s 34 := by
  sail_decode16 (0xe516#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 34)

private theorem agrees35 (s : RegisterMachine) (profile : DecodeProfile s) : At s 35 := by
  sail_decode32 (0x0105b283#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 35)

private theorem agrees36 (s : RegisterMachine) (profile : DecodeProfile s) : At s 36 := by
  sail_decode16 (0xf816#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 36)

private theorem agrees37 (s : RegisterMachine) (profile : DecodeProfile s) : At s 37 := by
  sail_decode16 (0xe916#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 37)

private theorem agrees38 (s : RegisterMachine) (profile : DecodeProfile s) : At s 38 := by
  sail_decode32 (0x0185b283#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 38)

private theorem agrees41 (s : RegisterMachine) (profile : DecodeProfile s) : At s 41 := by
  sail_decode16 (0xfc16#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 41)

private theorem agrees42 (s : RegisterMachine) (profile : DecodeProfile s) : At s 42 := by
  sail_decode16 (0xed16#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 42)

private theorem agrees43 (s : RegisterMachine) (profile : DecodeProfile s) : At s 43 := by
  sail_decode16 (0x4285#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 43)

private theorem agrees44 (s : RegisterMachine) (profile : DecodeProfile s) : At s 44 := by
  sail_decode16 (0xf116#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 44)

private theorem agrees45 (s : RegisterMachine) (profile : DecodeProfile s) : At s 45 := by
  sail_decode16 (0xf502#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 45)

private theorem agrees46 (s : RegisterMachine) (profile : DecodeProfile s) : At s 46 := by
  sail_decode16 (0xf902#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 46)

private theorem agrees47 (s : RegisterMachine) (profile : DecodeProfile s) : At s 47 := by
  sail_decode16 (0xfd02#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 47)

private theorem agrees48 (s : RegisterMachine) (profile : DecodeProfile s) : At s 48 := by
  sail_decode16 (0xe096#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 48)

private theorem agrees49 (s : RegisterMachine) (profile : DecodeProfile s) : At s 49 := by
  sail_decode16 (0xe482#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 49)

private theorem agrees50 (s : RegisterMachine) (profile : DecodeProfile s) : At s 50 := by
  sail_decode16 (0xe882#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 50)

private theorem agrees51 (s : RegisterMachine) (profile : DecodeProfile s) : At s 51 := by
  sail_decode16 (0xec82#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 51)

private theorem agrees52 (s : RegisterMachine) (profile : DecodeProfile s) : At s 52 := by
  sail_decode16 (0xf082#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 52)

private theorem agrees53 (s : RegisterMachine) (profile : DecodeProfile s) : At s 53 := by
  sail_decode16 (0xf482#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 53)

private theorem agrees54 (s : RegisterMachine) (profile : DecodeProfile s) : At s 54 := by
  sail_decode16 (0xf882#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 54)

private theorem agrees55 (s : RegisterMachine) (profile : DecodeProfile s) : At s 55 := by
  sail_decode16 (0xfc82#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 55)

private theorem agrees56 (s : RegisterMachine) (profile : DecodeProfile s) : At s 56 := by
  sail_decode16 (0x4a01#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 56)

private theorem agrees57 (s : RegisterMachine) (profile : DecodeProfile s) : At s 57 := by
  sail_decode32 (0x0fe00993#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 57)

private theorem agrees58 (s : RegisterMachine) (profile : DecodeProfile s) : At s 58 := by
  sail_decode32 (0x0069d293#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 58)

private theorem agrees59 (s : RegisterMachine) (profile : DecodeProfile s) : At s 59 := by
  sail_decode16 (0x028e#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 59)

private theorem agrees60 (s : RegisterMachine) (profile : DecodeProfile s) : At s 60 := by
  sail_decode16 (0x928a#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 60)

private theorem agrees61 (s : RegisterMachine) (profile : DecodeProfile s) : At s 61 := by
  sail_decode32 (0x0002b283#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 61)

private theorem agrees62 (s : RegisterMachine) (profile : DecodeProfile s) : At s 62 := by
  sail_decode32 (0x0132d2b3#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 62)

private theorem agrees63 (s : RegisterMachine) (profile : DecodeProfile s) : At s 63 := by
  sail_decode32 (0x0012fa93#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 63)

private theorem agrees64 (s : RegisterMachine) (profile : DecodeProfile s) : At s 64 := by
  sail_decode32 (0x015a4a33#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 64)

private theorem agrees65 (s : RegisterMachine) (profile : DecodeProfile s) : At s 65 := by
  sail_decode32 (0x414004b3#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 65)

private theorem agrees66 (s : RegisterMachine) (profile : DecodeProfile s) : At s 66 := by
  sail_decode16 (0x0088#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 66)

private theorem agrees67 (s : RegisterMachine) (profile : DecodeProfile s) : At s 67 := by
  sail_decode16 (0x010c#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 67)

private theorem agrees68 (s : RegisterMachine) (profile : DecodeProfile s) : At s 68 := by
  sail_decode16 (0x8626#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 68)

private theorem agrees69 (s : RegisterMachine) (profile : DecodeProfile s) : At s 69 := by
  sail_decode32 (0x6a4000ef#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 69)

private theorem agrees70 (s : RegisterMachine) (profile : DecodeProfile s) : At s 70 := by
  sail_decode16 (0x1088#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 70)

private theorem agrees71 (s : RegisterMachine) (profile : DecodeProfile s) : At s 71 := by
  sail_decode16 (0x110c#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 71)

private theorem agrees73 (s : RegisterMachine) (profile : DecodeProfile s) : At s 73 := by
  sail_decode32 (0x69a000ef#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 73)

private theorem agrees74 (s : RegisterMachine) (profile : DecodeProfile s) : At s 74 := by
  sail_decode16 (0x8a56#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 74)

private theorem agrees76 (s : RegisterMachine) (profile : DecodeProfile s) : At s 76 := by
  sail_decode16 (0x108c#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 76)

private theorem agrees77 (s : RegisterMachine) (profile : DecodeProfile s) : At s 77 := by
  sail_decode16 (0x0190#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 77)

private theorem agrees78 (s : RegisterMachine) (profile : DecodeProfile s) : At s 78 := by
  sail_decode32 (0x716000ef#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 78)

private theorem agrees79 (s : RegisterMachine) (profile : DecodeProfile s) : At s 79 := by
  sail_decode16 (0x0188#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 79)

private theorem agrees80 (s : RegisterMachine) (profile : DecodeProfile s) : At s 80 := by
  sail_decode16 (0x018c#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 80)

private theorem agrees81 (s : RegisterMachine) (profile : DecodeProfile s) : At s 81 := by
  sail_decode16 (0x1190#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 81)

private theorem agrees82 (s : RegisterMachine) (profile : DecodeProfile s) : At s 82 := by
  sail_decode32 (0x294000ef#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 82)

private theorem agrees85 (s : RegisterMachine) (profile : DecodeProfile s) : At s 85 := by
  sail_decode16 (0x0210#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 85)

private theorem agrees86 (s : RegisterMachine) (profile : DecodeProfile s) : At s 86 := by
  sail_decode32 (0x5b2000ef#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 86)

private theorem agrees87 (s : RegisterMachine) (profile : DecodeProfile s) : At s 87 := by
  sail_decode16 (0x0208#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 87)

private theorem agrees88 (s : RegisterMachine) (profile : DecodeProfile s) : At s 88 := by
  sail_decode16 (0x020c#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 88)

private theorem agrees89 (s : RegisterMachine) (profile : DecodeProfile s) : At s 89 := by
  sail_decode16 (0x1210#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 89)

private theorem agrees90 (s : RegisterMachine) (profile : DecodeProfile s) : At s 90 := by
  sail_decode32 (0x280000ef#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 90)

private theorem agrees91 (s : RegisterMachine) (profile : DecodeProfile s) : At s 91 := by
  sail_decode16 (0x1188#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 91)

private theorem agrees92 (s : RegisterMachine) (profile : DecodeProfile s) : At s 92 := by
  sail_decode16 (0x120c#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 92)

private theorem agrees93 (s : RegisterMachine) (profile : DecodeProfile s) : At s 93 := by
  sail_decode16 (0x0290#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 93)

private theorem agrees94 (s : RegisterMachine) (profile : DecodeProfile s) : At s 94 := by
  sail_decode32 (0x59e000ef#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 94)

private theorem agrees95 (s : RegisterMachine) (profile : DecodeProfile s) : At s 95 := by
  sail_decode16 (0x0108#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 95)

private theorem agrees97 (s : RegisterMachine) (profile : DecodeProfile s) : At s 97 := by
  sail_decode16 (0x1290#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 97)

private theorem agrees98 (s : RegisterMachine) (profile : DecodeProfile s) : At s 98 := by
  sail_decode32 (0x6e4000ef#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 98)

private theorem agrees101 (s : RegisterMachine) (profile : DecodeProfile s) : At s 101 := by
  sail_decode16 (0x0310#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 101)

private theorem agrees102 (s : RegisterMachine) (profile : DecodeProfile s) : At s 102 := by
  sail_decode32 (0x58a000ef#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 102)

private theorem agrees103 (s : RegisterMachine) (profile : DecodeProfile s) : At s 103 := by
  sail_decode16 (0x0308#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 103)

private theorem agrees105 (s : RegisterMachine) (profile : DecodeProfile s) : At s 105 := by
  sail_decode16 (0x1310#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 105)

private theorem agrees106 (s : RegisterMachine) (profile : DecodeProfile s) : At s 106 := by
  sail_decode32 (0x258000ef#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 106)

private theorem agrees107 (s : RegisterMachine) (profile : DecodeProfile s) : At s 107 := by
  sail_decode16 (0x1288#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 107)

private theorem agrees109 (s : RegisterMachine) (profile : DecodeProfile s) : At s 109 := by
  sail_decode16 (0x0390#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 109)

private theorem agrees110 (s : RegisterMachine) (profile : DecodeProfile s) : At s 110 := by
  sail_decode32 (0x24e000ef#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 110)

private theorem agrees111 (s : RegisterMachine) (profile : DecodeProfile s) : At s 111 := by
  sail_decode16 (0x1308#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 111)

private theorem agrees112 (s : RegisterMachine) (profile : DecodeProfile s) : At s 112 := by
  sail_decode16 (0x038c#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 112)

private theorem agrees113 (s : RegisterMachine) (profile : DecodeProfile s) : At s 113 := by
  sail_decode16 (0x1390#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 113)

private theorem agrees114 (s : RegisterMachine) (profile : DecodeProfile s) : At s 114 := by
  sail_decode32 (0x6bc000ef#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 114)

private theorem agrees115 (s : RegisterMachine) (profile : DecodeProfile s) : At s 115 := by
  sail_decode16 (0x1388#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 115)

private theorem agrees116 (s : RegisterMachine) (profile : DecodeProfile s) : At s 116 := by
  sail_decode16 (0x138c#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 116)

private theorem agrees117 (s : RegisterMachine) (profile : DecodeProfile s) : At s 117 := by
  sail_decode16 (0x0110#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 117)

private theorem agrees118 (s : RegisterMachine) (profile : DecodeProfile s) : At s 118 := by
  sail_decode32 (0x23a000ef#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 118)

private theorem agrees122 (s : RegisterMachine) (profile : DecodeProfile s) : At s 122 := by
  sail_decode32 (0x558000ef#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 122)

private theorem agrees126 (s : RegisterMachine) (profile : DecodeProfile s) : At s 126 := by
  sail_decode32 (0x226000ef#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 126)

private theorem agrees127 (s : RegisterMachine) (profile : DecodeProfile s) : At s 127 := by
  sail_decode16 (0x1008#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 127)

private theorem agrees128 (s : RegisterMachine) (profile : DecodeProfile s) : At s 128 := by
  sail_decode16 (0x128c#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 128)

private theorem agrees129 (s : RegisterMachine) (profile : DecodeProfile s) : At s 129 := by
  sail_decode16 (0x1110#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 129)

private theorem agrees130 (s : RegisterMachine) (profile : DecodeProfile s) : At s 130 := by
  sail_decode32 (0x21c000ef#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 130)

private theorem agrees133 (s : RegisterMachine) (profile : DecodeProfile s) : At s 133 := by
  sail_decode16 (0x0090#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 133)

private theorem agrees134 (s : RegisterMachine) (profile : DecodeProfile s) : At s 134 := by
  sail_decode32 (0x212000ef#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 134)

private theorem agrees136 (s : RegisterMachine) (profile : DecodeProfile s) : At s 136 := by
  sail_decode16 (0x0288#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 136)

private theorem agrees137 (s : RegisterMachine) (profile : DecodeProfile s) : At s 137 := by
  sail_decode32 (0x4aa000ef#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 137)

private theorem agrees141 (s : RegisterMachine) (profile : DecodeProfile s) : At s 141 := by
  sail_decode32 (0x678000ef#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 141)

private theorem agrees144 (s : RegisterMachine) (profile : DecodeProfile s) : At s 144 := by
  sail_decode16 (0x1090#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 144)

private theorem agrees145 (s : RegisterMachine) (profile : DecodeProfile s) : At s 145 := by
  sail_decode32 (0x1f6000ef#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 145)

private theorem agrees146 (s : RegisterMachine) (profile : DecodeProfile s) : At s 146 := by
  sail_decode16 (0x19fd#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 146)

private theorem agrees147 (s : RegisterMachine) (profile : DecodeProfile s) : At s 147 := by
  sail_decode32 (0xf009dde3#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 147)

private theorem agrees152 (s : RegisterMachine) (profile : DecodeProfile s) : At s 152 := by
  sail_decode32 (0x5d2000ef#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 152)

private theorem agrees156 (s : RegisterMachine) (profile : DecodeProfile s) : At s 156 := by
  sail_decode32 (0x5c8000ef#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 156)

private theorem agrees159 (s : RegisterMachine) (profile : DecodeProfile s) : At s 159 := by
  sail_decode32 (0x120000ef#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 159)

private theorem agrees163 (s : RegisterMachine) (profile : DecodeProfile s) : At s 163 := by
  sail_decode32 (0x1c6000ef#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 163)

private theorem agrees164 (s : RegisterMachine) (profile : DecodeProfile s) : At s 164 := by
  sail_decode16 (0x669a#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 164)

private theorem agrees165 (s : RegisterMachine) (profile : DecodeProfile s) : At s 165 := by
  sail_decode16 (0x673a#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 165)

private theorem agrees166 (s : RegisterMachine) (profile : DecodeProfile s) : At s 166 := by
  sail_decode16 (0x67da#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 166)

private theorem agrees167 (s : RegisterMachine) (profile : DecodeProfile s) : At s 167 := by
  sail_decode16 (0x687a#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 167)

private theorem agrees168 (s : RegisterMachine) (profile : DecodeProfile s) : At s 168 := by
  sail_decode32 (0x03f85293#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 168)

private theorem agrees169 (s : RegisterMachine) (profile : DecodeProfile s) : At s 169 := by
  sail_decode16 (0x0806#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 169)

private theorem agrees170 (s : RegisterMachine) (profile : DecodeProfile s) : At s 170 := by
  sail_decode32 (0x00185813#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 170)

private theorem agrees171 (s : RegisterMachine) (profile : DecodeProfile s) : At s 171 := by
  sail_decode16 (0x434d#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 171)

private theorem agrees172 (s : RegisterMachine) (profile : DecodeProfile s) : At s 172 := by
  sail_decode32 (0x026282b3#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 172)

private theorem agrees173 (s : RegisterMachine) (profile : DecodeProfile s) : At s 173 := by
  sail_decode16 (0x9696#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 173)

private theorem agrees174 (s : RegisterMachine) (profile : DecodeProfile s) : At s 174 := by
  sail_decode32 (0x0056b2b3#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 174)

private theorem agrees175 (s : RegisterMachine) (profile : DecodeProfile s) : At s 175 := by
  sail_decode16 (0x9716#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 175)

private theorem agrees176 (s : RegisterMachine) (profile : DecodeProfile s) : At s 176 := by
  sail_decode32 (0x005732b3#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 176)

private theorem agrees177 (s : RegisterMachine) (profile : DecodeProfile s) : At s 177 := by
  sail_decode16 (0x9796#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 177)

private theorem agrees178 (s : RegisterMachine) (profile : DecodeProfile s) : At s 178 := by
  sail_decode32 (0x0057b2b3#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 178)

private theorem agrees179 (s : RegisterMachine) (profile : DecodeProfile s) : At s 179 := by
  sail_decode16 (0x9816#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 179)

private theorem agrees192 (s : RegisterMachine) (profile : DecodeProfile s) : At s 192 := by
  sail_decode32 (0x01368e13#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 192)

private theorem agrees193 (s : RegisterMachine) (profile : DecodeProfile s) : At s 193 := by
  sail_decode32 (0x00de32b3#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 193)

private theorem agrees194 (s : RegisterMachine) (profile : DecodeProfile s) : At s 194 := by
  sail_decode32 (0x00570eb3#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 194)

private theorem agrees195 (s : RegisterMachine) (profile : DecodeProfile s) : At s 195 := by
  sail_decode32 (0x005eb2b3#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 195)

private theorem agrees196 (s : RegisterMachine) (profile : DecodeProfile s) : At s 196 := by
  sail_decode32 (0x00578f33#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 196)

private theorem agrees197 (s : RegisterMachine) (profile : DecodeProfile s) : At s 197 := by
  sail_decode32 (0x005f32b3#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 197)

private theorem agrees198 (s : RegisterMachine) (profile : DecodeProfile s) : At s 198 := by
  sail_decode32 (0x00580fb3#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 198)

private theorem agrees199 (s : RegisterMachine) (profile : DecodeProfile s) : At s 199 := by
  sail_decode32 (0x03ffd313#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 199)

private theorem agrees200 (s : RegisterMachine) (profile : DecodeProfile s) : At s 200 := by
  sail_decode32 (0x40600333#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 200)

private theorem agrees201 (s : RegisterMachine) (profile : DecodeProfile s) : At s 201 := by
  sail_decode16 (0x0f86#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 201)

private theorem agrees202 (s : RegisterMachine) (profile : DecodeProfile s) : At s 202 := by
  sail_decode32 (0x001fdf93#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 202)

private theorem agrees203 (s : RegisterMachine) (profile : DecodeProfile s) : At s 203 := by
  sail_decode32 (0x01c6c2b3#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 203)

private theorem agrees204 (s : RegisterMachine) (profile : DecodeProfile s) : At s 204 := by
  sail_decode32 (0x0062f2b3#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 204)

private theorem agrees205 (s : RegisterMachine) (profile : DecodeProfile s) : At s 205 := by
  sail_decode32 (0x0056c6b3#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 205)

private theorem agrees206 (s : RegisterMachine) (profile : DecodeProfile s) : At s 206 := by
  sail_decode32 (0x01d742b3#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 206)

private theorem agrees208 (s : RegisterMachine) (profile : DecodeProfile s) : At s 208 := by
  sail_decode32 (0x00574733#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 208)

private theorem agrees209 (s : RegisterMachine) (profile : DecodeProfile s) : At s 209 := by
  sail_decode32 (0x01e7c2b3#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 209)

private theorem agrees211 (s : RegisterMachine) (profile : DecodeProfile s) : At s 211 := by
  sail_decode32 (0x0057c7b3#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 211)

private theorem agrees212 (s : RegisterMachine) (profile : DecodeProfile s) : At s 212 := by
  sail_decode32 (0x01f842b3#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 212)

private theorem agrees214 (s : RegisterMachine) (profile : DecodeProfile s) : At s 214 := by
  sail_decode32 (0x00584833#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 214)

private theorem agrees215 (s : RegisterMachine) (profile : DecodeProfile s) : At s 215 := by
  sail_decode32 (0x00e6e2b3#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 215)

private theorem agrees216 (s : RegisterMachine) (profile : DecodeProfile s) : At s 216 := by
  sail_decode32 (0x00f2e2b3#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 216)

private theorem agrees217 (s : RegisterMachine) (profile : DecodeProfile s) : At s 217 := by
  sail_decode32 (0x0102e2b3#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 217)

private theorem agrees218 (s : RegisterMachine) (profile : DecodeProfile s) : At s 218 := by
  sail_decode16 (0x451d#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 218)

private theorem agrees219 (s : RegisterMachine) (profile : DecodeProfile s) : At s 219 := by
  sail_decode32 (0x00028b63#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 219)

private theorem agrees220 (s : RegisterMachine) (profile : DecodeProfile s) : At s 220 := by
  sail_decode32 (0x00d93023#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 220)

private theorem agrees221 (s : RegisterMachine) (profile : DecodeProfile s) : At s 221 := by
  sail_decode32 (0x00e93423#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 221)

private theorem agrees222 (s : RegisterMachine) (profile : DecodeProfile s) : At s 222 := by
  sail_decode32 (0x00f93823#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 222)

private theorem agrees223 (s : RegisterMachine) (profile : DecodeProfile s) : At s 223 := by
  sail_decode32 (0x01093c23#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 223)

private theorem agrees224 (s : RegisterMachine) (profile : DecodeProfile s) : At s 224 := by
  sail_decode16 (0x4501#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 224)

private theorem agrees225 (s : RegisterMachine) (profile : DecodeProfile s) : At s 225 := by
  sail_decode32 (0x20013083#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 225)

private theorem agrees226 (s : RegisterMachine) (profile : DecodeProfile s) : At s 226 := by
  sail_decode32 (0x20813403#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 226)

private theorem agrees227 (s : RegisterMachine) (profile : DecodeProfile s) : At s 227 := by
  sail_decode32 (0x21013483#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 227)

private theorem agrees228 (s : RegisterMachine) (profile : DecodeProfile s) : At s 228 := by
  sail_decode32 (0x21813903#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 228)

private theorem agrees229 (s : RegisterMachine) (profile : DecodeProfile s) : At s 229 := by
  sail_decode32 (0x22013983#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 229)

private theorem agrees230 (s : RegisterMachine) (profile : DecodeProfile s) : At s 230 := by
  sail_decode32 (0x22813a03#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 230)

private theorem agrees231 (s : RegisterMachine) (profile : DecodeProfile s) : At s 231 := by
  sail_decode32 (0x23013a83#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 231)

private theorem agrees232 (s : RegisterMachine) (profile : DecodeProfile s) : At s 232 := by
  sail_decode32 (0x23813b03#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 232)

private theorem agrees233 (s : RegisterMachine) (profile : DecodeProfile s) : At s 233 := by
  sail_decode32 (0x24013b83#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 233)

private theorem agrees234 (s : RegisterMachine) (profile : DecodeProfile s) : At s 234 := by
  sail_decode32 (0x24813c03#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 234)

private theorem agrees235 (s : RegisterMachine) (profile : DecodeProfile s) : At s 235 := by
  sail_decode32 (0x25013c83#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 235)

private theorem agrees236 (s : RegisterMachine) (profile : DecodeProfile s) : At s 236 := by
  sail_decode32 (0x25813d03#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 236)

private theorem agrees237 (s : RegisterMachine) (profile : DecodeProfile s) : At s 237 := by
  sail_decode32 (0x26013d83#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 237)

private theorem agrees238 (s : RegisterMachine) (profile : DecodeProfile s) : At s 238 := by
  sail_decode32 (0x27010113#32) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 238)

private theorem agrees239 (s : RegisterMachine) (profile : DecodeProfile s) : At s 239 := by
  sail_decode16 (0x8082#16) in s under profile as projectInstruction
    agrees ((fun idx => decodeChunk instructions[idx]!) 239)

private theorem same_chunk {s : RegisterMachine} {i j : Nat}
    (same : instructions[i]! = instructions[j]!) (known : At s j) : At s i := by
  unfold At ChunkImageDecodeAt at known ⊢
  dsimp only at known ⊢
  rw [same]
  exact known

private theorem batch0 (s : RegisterMachine) (profile : DecodeProfile s) (i : Nat)
    (inside : i ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]) : At s i := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact agrees0 s profile
  · exact agrees1 s profile
  · exact agrees2 s profile
  · exact agrees3 s profile
  · exact agrees4 s profile
  · exact agrees5 s profile
  · exact agrees6 s profile
  · exact agrees7 s profile
  · exact agrees8 s profile
  · exact agrees9 s profile
  · exact agrees10 s profile
  · exact agrees11 s profile
  · exact agrees12 s profile
  · exact agrees13 s profile
  · exact agrees14 s profile
  · exact agrees15 s profile
  · exact agrees16 s profile
  · exact agrees17 s profile
  · exact agrees18 s profile
  · exact agrees19 s profile
  · exact agrees20 s profile
  · exact agrees21 s profile
  · exact agrees22 s profile
  · exact agrees23 s profile
  · exact agrees24 s profile
  · exact agrees25 s profile
  · exact agrees26 s profile
  · exact agrees27 s profile
  · exact agrees28 s profile
  · exact agrees29 s profile

private theorem batch1 (s : RegisterMachine) (profile : DecodeProfile s) (i : Nat)
    (inside : i ∈ [30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]) : At s i := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact agrees30 s profile
  · exact agrees31 s profile
  · exact agrees32 s profile
  · exact agrees33 s profile
  · exact agrees34 s profile
  · exact agrees35 s profile
  · exact agrees36 s profile
  · exact agrees37 s profile
  · exact agrees38 s profile
  · exact same_chunk (j := 23) (by decide +kernel) (agrees23 s profile)
  · exact same_chunk (j := 24) (by decide +kernel) (agrees24 s profile)
  · exact agrees41 s profile
  · exact agrees42 s profile
  · exact agrees43 s profile
  · exact agrees44 s profile
  · exact agrees45 s profile
  · exact agrees46 s profile
  · exact agrees47 s profile
  · exact agrees48 s profile
  · exact agrees49 s profile
  · exact agrees50 s profile
  · exact agrees51 s profile
  · exact agrees52 s profile
  · exact agrees53 s profile
  · exact agrees54 s profile
  · exact agrees55 s profile
  · exact agrees56 s profile
  · exact agrees57 s profile
  · exact agrees58 s profile
  · exact agrees59 s profile

private theorem batch2 (s : RegisterMachine) (profile : DecodeProfile s) (i : Nat)
    (inside : i ∈ [60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89]) : At s i := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact agrees60 s profile
  · exact agrees61 s profile
  · exact agrees62 s profile
  · exact agrees63 s profile
  · exact agrees64 s profile
  · exact agrees65 s profile
  · exact agrees66 s profile
  · exact agrees67 s profile
  · exact agrees68 s profile
  · exact agrees69 s profile
  · exact agrees70 s profile
  · exact agrees71 s profile
  · exact same_chunk (j := 68) (by decide +kernel) (agrees68 s profile)
  · exact agrees73 s profile
  · exact agrees74 s profile
  · exact same_chunk (j := 66) (by decide +kernel) (agrees66 s profile)
  · exact agrees76 s profile
  · exact agrees77 s profile
  · exact agrees78 s profile
  · exact agrees79 s profile
  · exact agrees80 s profile
  · exact agrees81 s profile
  · exact agrees82 s profile
  · exact same_chunk (j := 66) (by decide +kernel) (agrees66 s profile)
  · exact same_chunk (j := 76) (by decide +kernel) (agrees76 s profile)
  · exact agrees85 s profile
  · exact agrees86 s profile
  · exact agrees87 s profile
  · exact agrees88 s profile
  · exact agrees89 s profile

private theorem batch3 (s : RegisterMachine) (profile : DecodeProfile s) (i : Nat)
    (inside : i ∈ [90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119]) : At s i := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact agrees90 s profile
  · exact agrees91 s profile
  · exact agrees92 s profile
  · exact agrees93 s profile
  · exact agrees94 s profile
  · exact agrees95 s profile
  · exact same_chunk (j := 71) (by decide +kernel) (agrees71 s profile)
  · exact agrees97 s profile
  · exact agrees98 s profile
  · exact same_chunk (j := 95) (by decide +kernel) (agrees95 s profile)
  · exact same_chunk (j := 71) (by decide +kernel) (agrees71 s profile)
  · exact agrees101 s profile
  · exact agrees102 s profile
  · exact agrees103 s profile
  · exact same_chunk (j := 80) (by decide +kernel) (agrees80 s profile)
  · exact agrees105 s profile
  · exact agrees106 s profile
  · exact agrees107 s profile
  · exact same_chunk (j := 88) (by decide +kernel) (agrees88 s profile)
  · exact agrees109 s profile
  · exact agrees110 s profile
  · exact agrees111 s profile
  · exact agrees112 s profile
  · exact agrees113 s profile
  · exact agrees114 s profile
  · exact agrees115 s profile
  · exact agrees116 s profile
  · exact agrees117 s profile
  · exact agrees118 s profile
  · exact same_chunk (j := 111) (by decide +kernel) (agrees111 s profile)

private theorem batch4 (s : RegisterMachine) (profile : DecodeProfile s) (i : Nat)
    (inside : i ∈ [120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149]) : At s i := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact same_chunk (j := 112) (by decide +kernel) (agrees112 s profile)
  · exact same_chunk (j := 113) (by decide +kernel) (agrees113 s profile)
  · exact agrees122 s profile
  · exact same_chunk (j := 115) (by decide +kernel) (agrees115 s profile)
  · exact same_chunk (j := 116) (by decide +kernel) (agrees116 s profile)
  · exact same_chunk (j := 97) (by decide +kernel) (agrees97 s profile)
  · exact agrees126 s profile
  · exact agrees127 s profile
  · exact agrees128 s profile
  · exact agrees129 s profile
  · exact agrees130 s profile
  · exact same_chunk (j := 91) (by decide +kernel) (agrees91 s profile)
  · exact same_chunk (j := 92) (by decide +kernel) (agrees92 s profile)
  · exact agrees133 s profile
  · exact agrees134 s profile
  · exact same_chunk (j := 116) (by decide +kernel) (agrees116 s profile)
  · exact agrees136 s profile
  · exact agrees137 s profile
  · exact same_chunk (j := 91) (by decide +kernel) (agrees91 s profile)
  · exact same_chunk (j := 116) (by decide +kernel) (agrees116 s profile)
  · exact same_chunk (j := 77) (by decide +kernel) (agrees77 s profile)
  · exact agrees141 s profile
  · exact same_chunk (j := 136) (by decide +kernel) (agrees136 s profile)
  · exact same_chunk (j := 80) (by decide +kernel) (agrees80 s profile)
  · exact agrees144 s profile
  · exact agrees145 s profile
  · exact agrees146 s profile
  · exact agrees147 s profile
  · exact same_chunk (j := 65) (by decide +kernel) (agrees65 s profile)
  · exact same_chunk (j := 66) (by decide +kernel) (agrees66 s profile)

private theorem batch5 (s : RegisterMachine) (profile : DecodeProfile s) (i : Nat)
    (inside : i ∈ [150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179]) : At s i := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact same_chunk (j := 67) (by decide +kernel) (agrees67 s profile)
  · exact same_chunk (j := 68) (by decide +kernel) (agrees68 s profile)
  · exact agrees152 s profile
  · exact same_chunk (j := 70) (by decide +kernel) (agrees70 s profile)
  · exact same_chunk (j := 71) (by decide +kernel) (agrees71 s profile)
  · exact same_chunk (j := 68) (by decide +kernel) (agrees68 s profile)
  · exact agrees156 s profile
  · exact same_chunk (j := 70) (by decide +kernel) (agrees70 s profile)
  · exact same_chunk (j := 116) (by decide +kernel) (agrees116 s profile)
  · exact agrees159 s profile
  · exact same_chunk (j := 66) (by decide +kernel) (agrees66 s profile)
  · exact same_chunk (j := 116) (by decide +kernel) (agrees116 s profile)
  · exact same_chunk (j := 101) (by decide +kernel) (agrees101 s profile)
  · exact agrees163 s profile
  · exact agrees164 s profile
  · exact agrees165 s profile
  · exact agrees166 s profile
  · exact agrees167 s profile
  · exact agrees168 s profile
  · exact agrees169 s profile
  · exact agrees170 s profile
  · exact agrees171 s profile
  · exact agrees172 s profile
  · exact agrees173 s profile
  · exact agrees174 s profile
  · exact agrees175 s profile
  · exact agrees176 s profile
  · exact agrees177 s profile
  · exact agrees178 s profile
  · exact agrees179 s profile

private theorem batch6 (s : RegisterMachine) (profile : DecodeProfile s) (i : Nat)
    (inside : i ∈ [180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209]) : At s i := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact same_chunk (j := 168) (by decide +kernel) (agrees168 s profile)
  · exact same_chunk (j := 169) (by decide +kernel) (agrees169 s profile)
  · exact same_chunk (j := 170) (by decide +kernel) (agrees170 s profile)
  · exact same_chunk (j := 171) (by decide +kernel) (agrees171 s profile)
  · exact same_chunk (j := 172) (by decide +kernel) (agrees172 s profile)
  · exact same_chunk (j := 173) (by decide +kernel) (agrees173 s profile)
  · exact same_chunk (j := 174) (by decide +kernel) (agrees174 s profile)
  · exact same_chunk (j := 175) (by decide +kernel) (agrees175 s profile)
  · exact same_chunk (j := 176) (by decide +kernel) (agrees176 s profile)
  · exact same_chunk (j := 177) (by decide +kernel) (agrees177 s profile)
  · exact same_chunk (j := 178) (by decide +kernel) (agrees178 s profile)
  · exact same_chunk (j := 179) (by decide +kernel) (agrees179 s profile)
  · exact agrees192 s profile
  · exact agrees193 s profile
  · exact agrees194 s profile
  · exact agrees195 s profile
  · exact agrees196 s profile
  · exact agrees197 s profile
  · exact agrees198 s profile
  · exact agrees199 s profile
  · exact agrees200 s profile
  · exact agrees201 s profile
  · exact agrees202 s profile
  · exact agrees203 s profile
  · exact agrees204 s profile
  · exact agrees205 s profile
  · exact agrees206 s profile
  · exact same_chunk (j := 204) (by decide +kernel) (agrees204 s profile)
  · exact agrees208 s profile
  · exact agrees209 s profile

private theorem batch7 (s : RegisterMachine) (profile : DecodeProfile s) (i : Nat)
    (inside : i ∈ [210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239]) : At s i := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact same_chunk (j := 204) (by decide +kernel) (agrees204 s profile)
  · exact agrees211 s profile
  · exact agrees212 s profile
  · exact same_chunk (j := 204) (by decide +kernel) (agrees204 s profile)
  · exact agrees214 s profile
  · exact agrees215 s profile
  · exact agrees216 s profile
  · exact agrees217 s profile
  · exact agrees218 s profile
  · exact agrees219 s profile
  · exact agrees220 s profile
  · exact agrees221 s profile
  · exact agrees222 s profile
  · exact agrees223 s profile
  · exact agrees224 s profile
  · exact agrees225 s profile
  · exact agrees226 s profile
  · exact agrees227 s profile
  · exact agrees228 s profile
  · exact agrees229 s profile
  · exact agrees230 s profile
  · exact agrees231 s profile
  · exact agrees232 s profile
  · exact agrees233 s profile
  · exact agrees234 s profile
  · exact agrees235 s profile
  · exact agrees236 s profile
  · exact agrees237 s profile
  · exact agrees238 s profile
  · exact agrees239 s profile

theorem x25519LadderDecode (s : RegisterMachine) (i : Nat) (profile : DecodeProfile s)
    (inside : i < instructions.length) :
    ChunkImageDecodeAt projectInstruction decodeChunk instructions s i := by
  have count : instructions.length = 240 := by decide +kernel
  rw [count] at inside
  by_cases before0 : i < 30
  · apply batch0 s profile i
    have covered : i ∈ List.range' 0 30 := by
      rw [List.mem_range']
      exact ⟨i - 0, by omega, by simp only [Nat.mul_one, Nat.one_mul]; omega⟩
    have bounds : List.range' 0 30 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29] := by decide +kernel
    rwa [bounds] at covered
  by_cases before1 : i < 60
  · apply batch1 s profile i
    have covered : i ∈ List.range' 30 30 := by
      rw [List.mem_range']
      exact ⟨i - 30, by omega, by simp only [Nat.mul_one, Nat.one_mul]; omega⟩
    have bounds : List.range' 30 30 = [30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59] := by decide +kernel
    rwa [bounds] at covered
  by_cases before2 : i < 90
  · apply batch2 s profile i
    have covered : i ∈ List.range' 60 30 := by
      rw [List.mem_range']
      exact ⟨i - 60, by omega, by simp only [Nat.mul_one, Nat.one_mul]; omega⟩
    have bounds : List.range' 60 30 = [60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] := by decide +kernel
    rwa [bounds] at covered
  by_cases before3 : i < 120
  · apply batch3 s profile i
    have covered : i ∈ List.range' 90 30 := by
      rw [List.mem_range']
      exact ⟨i - 90, by omega, by simp only [Nat.mul_one, Nat.one_mul]; omega⟩
    have bounds : List.range' 90 30 = [90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] := by decide +kernel
    rwa [bounds] at covered
  by_cases before4 : i < 150
  · apply batch4 s profile i
    have covered : i ∈ List.range' 120 30 := by
      rw [List.mem_range']
      exact ⟨i - 120, by omega, by simp only [Nat.mul_one, Nat.one_mul]; omega⟩
    have bounds : List.range' 120 30 = [120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149] := by decide +kernel
    rwa [bounds] at covered
  by_cases before5 : i < 180
  · apply batch5 s profile i
    have covered : i ∈ List.range' 150 30 := by
      rw [List.mem_range']
      exact ⟨i - 150, by omega, by simp only [Nat.mul_one, Nat.one_mul]; omega⟩
    have bounds : List.range' 150 30 = [150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179] := by decide +kernel
    rwa [bounds] at covered
  by_cases before6 : i < 210
  · apply batch6 s profile i
    have covered : i ∈ List.range' 180 30 := by
      rw [List.mem_range']
      exact ⟨i - 180, by omega, by simp only [Nat.mul_one, Nat.one_mul]; omega⟩
    have bounds : List.range' 180 30 = [180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209] := by decide +kernel
    rwa [bounds] at covered
  apply batch7 s profile i
  have covered : i ∈ List.range' 210 30 := by
    rw [List.mem_range']
    exact ⟨i - 210, by omega, by simp only [Nat.mul_one, Nat.one_mul]; omega⟩
  have bounds : List.range' 210 30 = [210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239] := by decide +kernel
  rwa [bounds] at covered

end Crypto.RISCV64.SailPort
