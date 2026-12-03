import Proofs.RISCV64.Generated.SailSHA256Decode
import Proofs.RISCV64.SailControlFlow
namespace Crypto.RISCV64.SailPort
open LeanRV64D
set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

private theorem shaExtra20 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 20 := by
  sail_decode16 (0x0085#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 20)

private theorem shaExtra24 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 24 := by
  sail_decode16 (0x0105#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 24)

private theorem shaExtra68 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 68 := by
  sail_decode32 (0x9e130063#32) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 68)

private theorem shaExtra78 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 78 := by
  sail_decode16 (0x1201#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 78)

private theorem shaExtra88 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 88 := by
  sail_decode16 (0x01ee#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 88)

private theorem shaExtra96 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 96 := by
  sail_decode16 (0x01ee#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 96)

private theorem shaExtra112 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 112 := by
  sail_decode16 (0x0800#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 112)

private theorem shaExtra122 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 122 := by
  sail_decode16 (0x0380#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 122)

private theorem shaExtra136 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 136 := by
  sail_decode16 (0x0068#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 136)

private theorem shaExtra142 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 142 := by
  sail_decode16 (0x0382#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 142)

private theorem shaExtra150 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 150 := by
  sail_decode16 (0x0302#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 150)

private theorem shaExtra158 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 158 := by
  sail_decode16 (0x0282#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 158)

private theorem shaExtra166 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 166 := by
  sail_decode16 (0x0202#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 166)

private theorem shaExtra174 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 174 := by
  sail_decode16 (0x0182#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 174)

private theorem shaExtra182 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 182 := by
  sail_decode16 (0x0102#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 182)

private theorem shaExtra190 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 190 := by
  sail_decode16 (0x0082#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 190)

private theorem shaExtra216 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 216 := by
  sail_decode16 (0x0082#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 216)

private theorem shaExtra222 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 222 := by
  sail_decode16 (0x0102#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 222)

private theorem shaExtra228 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 228 := by
  sail_decode16 (0x0182#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 228)

private theorem shaExtra262 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 262 := by
  sail_decode32 (0xcf030013#32) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 262)

private theorem shaExtra266 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 266 := by
  sail_decode32 (0xcf830023#32) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 266)

private theorem shaExtra274 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 274 := by
  sail_decode16 (0x018e#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 274)

private theorem shaExtra282 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 282 := by
  sail_decode16 (0x01de#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 282)

private theorem shaExtra286 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 286 := by
  sail_decode16 (0x01ee#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 286)

private theorem shaExtra290 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 290 := by
  sail_decode16 (0x01fe#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 290)

private theorem shaExtra326 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 326 := by
  sail_decode16 (0x0192#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 326)

private theorem shaExtra330 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 330 := by
  sail_decode16 (0x01de#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 330)

private theorem shaExtra334 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 334 := by
  sail_decode16 (0x0122#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 334)

private theorem shaExtra338 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 338 := by
  sail_decode16 (0x00e2#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 338)

private theorem shaExtra342 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 342 := by
  sail_decode16 (0x01ee#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 342)

private theorem shaExtra346 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 346 := by
  sail_decode16 (0x01de#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 346)

private theorem shaExtra354 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 354 := by
  sail_decode16 (0x01de#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 354)

private theorem shaExtra362 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 362 := by
  sail_decode16 (0x0112#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 362)

private theorem shaExtra366 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 366 := by
  sail_decode16 (0x00f2#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 366)

private theorem shaExtra370 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 370 := by
  sail_decode16 (0x01ee#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 370)

private theorem shaExtra374 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 374 := by
  sail_decode16 (0x0132#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 374)

private theorem shaExtra378 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 378 := by
  sail_decode16 (0x00d2#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 378)

private theorem shaExtra386 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 386 := by
  sail_decode16 (0x01ee#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 386)

private theorem shaExtra390 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 390 := by
  sail_decode16 (0x00a2#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 390)

private theorem shaExtra394 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 394 := by
  sail_decode16 (0x01ee#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 394)

private theorem shaExtra414 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 414 := by
  sail_decode16 (0x01de#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 414)

private theorem shaExtra424 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 424 := by
  sail_decode16 (0x0400#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 424)

private theorem shaExtra440 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 440 := by
  sail_decode16 (0x1081#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 440)

private theorem shaExtra444 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 444 := by
  sail_decode16 (0x10c1#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 444)

private theorem shaExtra448 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 448 := by
  sail_decode16 (0x1101#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 448)

private theorem shaExtra452 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 452 := by
  sail_decode16 (0x1141#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 452)

private theorem shaExtra456 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 456 := by
  sail_decode16 (0x1181#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 456)

private theorem shaExtra460 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 460 := by
  sail_decode16 (0x11c1#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 460)

private theorem shaExtra470 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 470 := by
  sail_decode16 (0x01aa#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 470)

private theorem shaExtra478 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 478 := by
  sail_decode16 (0x00ba#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 478)

private theorem shaExtra482 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 482 := by
  sail_decode16 (0x015a#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 482)

private theorem shaExtra494 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 494 := by
  sail_decode16 (0x019a#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 494)

private theorem shaExtra514 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 514 := by
  sail_decode16 (0x016a#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 514)

private theorem shaExtra518 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 518 := by
  sail_decode16 (0x0142#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 518)

private theorem shaExtra522 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 522 := by
  sail_decode16 (0x0162#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 522)

private theorem shaExtra558 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 558 := by
  sail_decode16 (0x0179#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 558)

private theorem shaExtra562 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 562 := by
  sail_decode16 (0x0024#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 562)

private theorem shaExtra566 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 566 := by
  sail_decode16 (0x01e4#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 566)

private theorem shaExtra574 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 574 := by
  sail_decode16 (0x00d4#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 574)

private theorem shaExtra578 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 578 := by
  sail_decode16 (0x0134#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 578)

private theorem shaExtra590 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 590 := by
  sail_decode16 (0x0164#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 590)

private theorem shaExtra594 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 594 := by
  sail_decode16 (0x00a4#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 594)

private theorem shaExtra610 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 610 := by
  sail_decode16 (0x0094#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 610)

private theorem shaExtra614 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 614 := by
  sail_decode16 (0x0122#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 614)

private theorem shaExtra618 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 618 := by
  sail_decode16 (0x0094#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 618)

private theorem shaExtra648 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 648 := by
  sail_decode16 (0x0400#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 648)

private theorem shaExtra660 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 660 := by
  sail_decode16 (0x0082#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 660)

private theorem shaExtra672 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 672 := by
  sail_decode16 (0x0092#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 672)

private theorem shaExtra680 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 680 := by
  sail_decode16 (0x1081#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 680)

private theorem shaExtra684 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 684 := by
  sail_decode16 (0x0122#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 684)

private theorem shaExtra692 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 692 := by
  sail_decode16 (0x10c1#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 692)

private theorem shaExtra696 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 696 := by
  sail_decode16 (0x0132#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 696)

private theorem shaExtra704 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 704 := by
  sail_decode16 (0x1101#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 704)

private theorem shaExtra708 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 708 := by
  sail_decode16 (0x0142#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 708)

private theorem shaExtra716 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 716 := by
  sail_decode16 (0x1141#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 716)

private theorem shaExtra720 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 720 := by
  sail_decode16 (0x0152#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 720)

private theorem shaExtra728 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 728 := by
  sail_decode16 (0x1181#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 728)

private theorem shaExtra732 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 732 := by
  sail_decode16 (0x0162#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 732)

private theorem shaExtra740 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 740 := by
  sail_decode16 (0x11c1#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 740)

private theorem shaExtra744 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 744 := by
  sail_decode16 (0x0172#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 744)

private theorem shaExtra752 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 752 := by
  sail_decode16 (0x0406#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 752)

private theorem shaExtra774 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 774 := by
  sail_decode16 (0x0182#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 774)

private theorem shaExtra782 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 782 := by
  sail_decode16 (0x0102#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 782)

private theorem shaExtra790 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 790 := by
  sail_decode16 (0x0082#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 790)

private theorem shaExtra806 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 806 := by
  sail_decode16 (0x0182#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 806)

private theorem shaExtra814 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 814 := by
  sail_decode16 (0x0102#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 814)

private theorem shaExtra822 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 822 := by
  sail_decode16 (0x0082#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 822)

private theorem shaExtra834 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 834 := by
  sail_decode16 (0x1081#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 834)

private theorem shaExtra838 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 838 := by
  sail_decode16 (0x0182#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 838)

private theorem shaExtra846 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 846 := by
  sail_decode16 (0x0102#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 846)

private theorem shaExtra854 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 854 := by
  sail_decode16 (0x0082#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 854)

private theorem shaExtra866 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 866 := by
  sail_decode16 (0x10c1#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 866)

private theorem shaExtra870 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 870 := by
  sail_decode16 (0x0182#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 870)

private theorem shaExtra878 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 878 := by
  sail_decode16 (0x0102#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 878)

private theorem shaExtra886 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 886 := by
  sail_decode16 (0x0082#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 886)

private theorem shaExtra898 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 898 := by
  sail_decode16 (0x1101#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 898)

private theorem shaExtra902 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 902 := by
  sail_decode16 (0x0182#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 902)

private theorem shaExtra910 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 910 := by
  sail_decode16 (0x0102#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 910)

private theorem shaExtra918 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 918 := by
  sail_decode16 (0x0082#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 918)

private theorem shaExtra930 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 930 := by
  sail_decode16 (0x1141#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 930)

private theorem shaExtra934 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 934 := by
  sail_decode16 (0x0182#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 934)

private theorem shaExtra942 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 942 := by
  sail_decode16 (0x0102#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 942)

private theorem shaExtra950 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 950 := by
  sail_decode16 (0x0082#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 950)

private theorem shaExtra962 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 962 := by
  sail_decode16 (0x1181#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 962)

private theorem shaExtra966 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 966 := by
  sail_decode16 (0x0182#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 966)

private theorem shaExtra974 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 974 := by
  sail_decode16 (0x0102#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 974)

private theorem shaExtra982 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 982 := by
  sail_decode16 (0x0082#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 982)

private theorem shaExtra994 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 994 := by
  sail_decode16 (0x11c1#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 994)

private theorem shaExtra998 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 998 := by
  sail_decode16 (0x0182#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 998)

private theorem shaExtra1006 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 1006 := by
  sail_decode16 (0x0102#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 1006)

private theorem shaExtra1014 (m : RegisterMachine) (p : DecodeProfile m) : SHAImageDecodeAt m 1014 := by
  sail_decode16 (0x0082#16) in m under p as shaInstruction
    agrees (Crypto.RISCV64.decodeAt 1014)

def shaExtraOffsets : List Nat := [20, 24, 68, 78, 88, 96, 112, 122, 136, 142, 150, 158, 166, 174, 182, 190, 216, 222, 228, 262, 266, 274, 282, 286, 290, 326, 330, 334, 338, 342, 346, 354, 362, 366, 370, 374, 378, 386, 390, 394, 414, 424, 440, 444, 448, 452, 456, 460, 470, 478, 482, 494, 514, 518, 522, 558, 562, 566, 574, 578, 590, 594, 610, 614, 618, 648, 660, 672, 680, 684, 692, 696, 704, 708, 716, 720, 728, 732, 740, 744, 752, 774, 782, 790, 806, 814, 822, 834, 838, 846, 854, 866, 870, 878, 886, 898, 902, 910, 918, 930, 934, 942, 950, 962, 966, 974, 982, 994, 998, 1006, 1014]

private theorem certifyCons {P : Nat → Prop} {start : Nat} {rest : List Nat}
    (h : P start) (later : ∀ off ∈ rest, P off) : ∀ off ∈ start :: rest, P off := by
  intro off member
  rcases List.mem_cons.mp member with rfl | remaining
  · exact h
  · exact later off remaining

theorem shaExtraDecode (m : RegisterMachine) (profile : DecodeProfile m) :
    ∀ off ∈ shaExtraOffsets, SHAImageDecodeAt m off := by
  unfold shaExtraOffsets
  apply certifyCons (shaExtra20 m profile)
  apply certifyCons (shaExtra24 m profile)
  apply certifyCons (shaExtra68 m profile)
  apply certifyCons (shaExtra78 m profile)
  apply certifyCons (shaExtra88 m profile)
  apply certifyCons (shaExtra96 m profile)
  apply certifyCons (shaExtra112 m profile)
  apply certifyCons (shaExtra122 m profile)
  apply certifyCons (shaExtra136 m profile)
  apply certifyCons (shaExtra142 m profile)
  apply certifyCons (shaExtra150 m profile)
  apply certifyCons (shaExtra158 m profile)
  apply certifyCons (shaExtra166 m profile)
  apply certifyCons (shaExtra174 m profile)
  apply certifyCons (shaExtra182 m profile)
  apply certifyCons (shaExtra190 m profile)
  apply certifyCons (shaExtra216 m profile)
  apply certifyCons (shaExtra222 m profile)
  apply certifyCons (shaExtra228 m profile)
  apply certifyCons (shaExtra262 m profile)
  apply certifyCons (shaExtra266 m profile)
  apply certifyCons (shaExtra274 m profile)
  apply certifyCons (shaExtra282 m profile)
  apply certifyCons (shaExtra286 m profile)
  apply certifyCons (shaExtra290 m profile)
  apply certifyCons (shaExtra326 m profile)
  apply certifyCons (shaExtra330 m profile)
  apply certifyCons (shaExtra334 m profile)
  apply certifyCons (shaExtra338 m profile)
  apply certifyCons (shaExtra342 m profile)
  apply certifyCons (shaExtra346 m profile)
  apply certifyCons (shaExtra354 m profile)
  apply certifyCons (shaExtra362 m profile)
  apply certifyCons (shaExtra366 m profile)
  apply certifyCons (shaExtra370 m profile)
  apply certifyCons (shaExtra374 m profile)
  apply certifyCons (shaExtra378 m profile)
  apply certifyCons (shaExtra386 m profile)
  apply certifyCons (shaExtra390 m profile)
  apply certifyCons (shaExtra394 m profile)
  apply certifyCons (shaExtra414 m profile)
  apply certifyCons (shaExtra424 m profile)
  apply certifyCons (shaExtra440 m profile)
  apply certifyCons (shaExtra444 m profile)
  apply certifyCons (shaExtra448 m profile)
  apply certifyCons (shaExtra452 m profile)
  apply certifyCons (shaExtra456 m profile)
  apply certifyCons (shaExtra460 m profile)
  apply certifyCons (shaExtra470 m profile)
  apply certifyCons (shaExtra478 m profile)
  apply certifyCons (shaExtra482 m profile)
  apply certifyCons (shaExtra494 m profile)
  apply certifyCons (shaExtra514 m profile)
  apply certifyCons (shaExtra518 m profile)
  apply certifyCons (shaExtra522 m profile)
  apply certifyCons (shaExtra558 m profile)
  apply certifyCons (shaExtra562 m profile)
  apply certifyCons (shaExtra566 m profile)
  apply certifyCons (shaExtra574 m profile)
  apply certifyCons (shaExtra578 m profile)
  apply certifyCons (shaExtra590 m profile)
  apply certifyCons (shaExtra594 m profile)
  apply certifyCons (shaExtra610 m profile)
  apply certifyCons (shaExtra614 m profile)
  apply certifyCons (shaExtra618 m profile)
  apply certifyCons (shaExtra648 m profile)
  apply certifyCons (shaExtra660 m profile)
  apply certifyCons (shaExtra672 m profile)
  apply certifyCons (shaExtra680 m profile)
  apply certifyCons (shaExtra684 m profile)
  apply certifyCons (shaExtra692 m profile)
  apply certifyCons (shaExtra696 m profile)
  apply certifyCons (shaExtra704 m profile)
  apply certifyCons (shaExtra708 m profile)
  apply certifyCons (shaExtra716 m profile)
  apply certifyCons (shaExtra720 m profile)
  apply certifyCons (shaExtra728 m profile)
  apply certifyCons (shaExtra732 m profile)
  apply certifyCons (shaExtra740 m profile)
  apply certifyCons (shaExtra744 m profile)
  apply certifyCons (shaExtra752 m profile)
  apply certifyCons (shaExtra774 m profile)
  apply certifyCons (shaExtra782 m profile)
  apply certifyCons (shaExtra790 m profile)
  apply certifyCons (shaExtra806 m profile)
  apply certifyCons (shaExtra814 m profile)
  apply certifyCons (shaExtra822 m profile)
  apply certifyCons (shaExtra834 m profile)
  apply certifyCons (shaExtra838 m profile)
  apply certifyCons (shaExtra846 m profile)
  apply certifyCons (shaExtra854 m profile)
  apply certifyCons (shaExtra866 m profile)
  apply certifyCons (shaExtra870 m profile)
  apply certifyCons (shaExtra878 m profile)
  apply certifyCons (shaExtra886 m profile)
  apply certifyCons (shaExtra898 m profile)
  apply certifyCons (shaExtra902 m profile)
  apply certifyCons (shaExtra910 m profile)
  apply certifyCons (shaExtra918 m profile)
  apply certifyCons (shaExtra930 m profile)
  apply certifyCons (shaExtra934 m profile)
  apply certifyCons (shaExtra942 m profile)
  apply certifyCons (shaExtra950 m profile)
  apply certifyCons (shaExtra962 m profile)
  apply certifyCons (shaExtra966 m profile)
  apply certifyCons (shaExtra974 m profile)
  apply certifyCons (shaExtra982 m profile)
  apply certifyCons (shaExtra994 m profile)
  apply certifyCons (shaExtra998 m profile)
  apply certifyCons (shaExtra1006 m profile)
  apply certifyCons (shaExtra1014 m profile)
  simp

end Crypto.RISCV64.SailPort
