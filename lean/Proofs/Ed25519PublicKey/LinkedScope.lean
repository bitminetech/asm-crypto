import Proofs.HMACSHA256.RegionSlice
import Proofs.Borrow

namespace Crypto.Ed25519.PublicKey

open Crypto.Baseline

inductive LinkedProfile where
  | x86Unix | x86Windows | armUnix | armWindows | rvLinux
  deriving DecidableEq

inductive LinkedRoutine where
  | publicKey | expand | pointMul | pointAdd | pointDouble | pointEncode
  | fieldPower | fieldFreeze | fieldMul | fieldAdd | fieldSub
  | sha512 | shaInit | shaUpdate | shaFinal | shaBlocks
  deriving DecidableEq

inductive LinkedLiteral where
  | basePoint | twiceCoefficient | exponent | roundConstants | initialHash | blockCount
  deriving DecidableEq

abbrev LinkedExtent := BitVec 64 × Nat

def routineExtent : LinkedProfile → LinkedRoutine → LinkedExtent
  | .x86Unix, .publicKey | .x86Windows, .publicKey => (0#64, 89)
  | .x86Unix, .expand | .x86Windows, .expand => (1040#64, 115)
  | .x86Unix, .pointMul | .x86Windows, .pointMul => (2640#64, 630)
  | .x86Unix, .pointAdd | .x86Windows, .pointAdd => (3280#64, 855)
  | .x86Unix, .pointDouble | .x86Windows, .pointDouble => (4144#64, 542)
  | .x86Unix, .pointEncode | .x86Windows, .pointEncode => (4688#64, 164)
  | .x86Unix, .fieldPower | .x86Windows, .fieldPower => (5984#64, 214)
  | .x86Unix, .fieldFreeze | .x86Windows, .fieldFreeze => (6208#64, 142)
  | .x86Unix, .fieldMul | .x86Windows, .fieldMul => (6352#64, 540)
  | .x86Unix, .fieldAdd | .x86Windows, .fieldAdd => (6896#64, 76)
  | .x86Unix, .fieldSub | .x86Windows, .fieldSub => (6976#64, 76)
  | .x86Unix, .sha512 => (-2624#64, 76)
  | .x86Unix, .shaInit => (-2544#64, 83)
  | .x86Unix, .shaUpdate => (-2448#64, 305)
  | .x86Unix, .shaFinal => (-2128#64, 275)
  | .x86Unix, .shaBlocks => (-1840#64, 1135)
  | .x86Windows, .sha512 => (31808#64, 76)
  | .x86Windows, .shaInit => (31888#64, 83)
  | .x86Windows, .shaUpdate => (31984#64, 305)
  | .x86Windows, .shaFinal => (32304#64, 275)
  | .x86Windows, .shaBlocks => (32592#64, 1135)
  | .armUnix, .publicKey | .armWindows, .publicKey => (0#64, 112)
  | .armUnix, .expand | .armWindows, .expand => (832#64, 156)
  | .armUnix, .pointMul | .armWindows, .pointMul => (2384#64, 444)
  | .armUnix, .pointAdd | .armWindows, .pointAdd => (2832#64, 552)
  | .armUnix, .pointDouble | .armWindows, .pointDouble => (3392#64, 392)
  | .armUnix, .pointEncode | .armWindows, .pointEncode => (3792#64, 168)
  | .armUnix, .fieldPower | .armWindows, .fieldPower => (4768#64, 180)
  | .armUnix, .fieldFreeze | .armWindows, .fieldFreeze => (4960#64, 120)
  | .armUnix, .fieldMul | .armWindows, .fieldMul => (5088#64, 588)
  | .armUnix, .fieldAdd | .armWindows, .fieldAdd => (5680#64, 84)
  | .armUnix, .fieldSub | .armWindows, .fieldSub => (5776#64, 84)
  | .armUnix, .sha512 => (-2352#64, 108)
  | .armUnix, .shaInit => (-2240#64, 48)
  | .armUnix, .shaUpdate => (-2192#64, 296)
  | .armUnix, .shaFinal => (-1888#64, 228)
  | .armUnix, .shaBlocks => (-1648#64, 932)
  | .armWindows, .sha512 => (25168#64, 108)
  | .armWindows, .shaInit => (25280#64, 48)
  | .armWindows, .shaUpdate => (25328#64, 296)
  | .armWindows, .shaFinal => (25632#64, 228)
  | .armWindows, .shaBlocks => (25872#64, 932)
  | .rvLinux, .publicKey => (0#64, 96)
  | .rvLinux, .expand => (880#64, 138)
  | .rvLinux, .pointMul => (2752#64, 386)
  | .rvLinux, .pointAdd => (3136#64, 502)
  | .rvLinux, .pointDouble => (3648#64, 304)
  | .rvLinux, .pointEncode => (3952#64, 158)
  | .rvLinux, .fieldPower => (4736#64, 178)
  | .rvLinux, .fieldFreeze => (4912#64, 186)
  | .rvLinux, .fieldMul => (5104#64, 660)
  | .rvLinux, .fieldAdd => (5776#64, 170)
  | .rvLinux, .fieldSub => (5952#64, 202)
  | .rvLinux, .sha512 => (-3040#64, 88)
  | .rvLinux, .shaInit => (-2944#64, 82)
  | .rvLinux, .shaUpdate => (-2864#64, 276)
  | .rvLinux, .shaFinal => (-2576#64, 318)
  | .rvLinux, .shaBlocks => (-2256#64, 1540)

def literalExtent : LinkedProfile → LinkedLiteral → LinkedExtent
  | .x86Unix, .basePoint | .x86Windows, .basePoint => (7352#64, 128)
  | .x86Unix, .twiceCoefficient | .x86Windows, .twiceCoefficient => (7120#64, 32)
  | .x86Unix, .exponent | .x86Windows, .exponent => (7056#64, 32)
  | .x86Unix, .roundConstants => (-704#64, 640)
  | .armUnix, .roundConstants | .rvLinux, .roundConstants => (-712#64, 640)
  | .x86Unix, .initialHash => (-64#64, 64)
  | .armUnix, .initialHash | .rvLinux, .initialHash => (-72#64, 64)
  | .x86Windows, .roundConstants => (33728#64, 640)
  | .x86Windows, .initialHash => (34368#64, 64)
  | .armUnix, .basePoint | .armWindows, .basePoint => (6160#64, 128)
  | .armUnix, .twiceCoefficient | .armWindows, .twiceCoefficient => (5928#64, 32)
  | .armUnix, .exponent | .armWindows, .exponent => (5864#64, 32)
  | .armWindows, .roundConstants => (26808#64, 640)
  | .armWindows, .initialHash => (27448#64, 64)
  | .rvLinux, .basePoint => (6448#64, 128)
  | .rvLinux, .twiceCoefficient => (6216#64, 32)
  | .rvLinux, .exponent => (6152#64, 32)
  | .armUnix, .blockCount => (-8#64, 8)
  | .armWindows, .blockCount => (27512#64, 8)
  | .x86Unix, .blockCount => (0#64, 0)
  | .x86Windows, .blockCount => (0#64, 0)
  | .rvLinux, .blockCount => (0#64, 0)

def regionAt (base : BitVec 64) (extent : LinkedExtent) : Region :=
  ⟨base + extent.1, extent.2⟩

def routineRegion (profile : LinkedProfile) (base : BitVec 64) (routine : LinkedRoutine) : Region :=
  regionAt base (routineExtent profile routine)

def literalRegion (profile : LinkedProfile) (base : BitVec 64) (pool : LinkedLiteral) : Region :=
  regionAt base (literalExtent profile pool)

def privateStackBytes : LinkedProfile → Nat
  | .x86Unix | .x86Windows => 1416
  | .armUnix | .armWindows => 1504
  | .rvLinux => 1664

def stackAllocation (profile : LinkedProfile) (sp : BitVec 64) : Region :=
  Crypto.HMACSHA256.stackRegion sp (privateStackBytes profile)

def seedRegion (seed : BitVec 64) : Region := ⟨seed, 32⟩
def outputRegion (output : BitVec 64) : Region := ⟨output, 32⟩
def incomingReturn (profile : LinkedProfile) (sp : BitVec 64) : Region :=
  match profile with
  | .x86Unix | .x86Windows => ⟨sp, 8⟩
  | .armUnix | .armWindows | .rvLinux => ⟨sp, 0⟩

def callScope (profile : LinkedProfile) (base sp seed output : BitVec 64) : BorrowScope where
  shared p := (∃ routine, (routineRegion profile base routine).Contains p) ∨
    (∃ pool, (literalRegion profile base pool).Contains p) ∨ (seedRegion seed).Contains p ∨
    (incomingReturn profile sp).Contains p
  exclusive p := (stackAllocation profile sp).Contains p ∨ (outputRegion output).Contains p

theorem nativeStackBound (profile : LinkedProfile) (sp : BitVec 64) :
    (privateStackBytes profile + (incomingReturn profile sp).bytes) =
      match profile with
      | .x86Unix | .x86Windows => 1424
      | .armUnix | .armWindows => 1504
      | .rvLinux => 1664 := by
  cases profile <;> rfl

end Crypto.Ed25519.PublicKey
