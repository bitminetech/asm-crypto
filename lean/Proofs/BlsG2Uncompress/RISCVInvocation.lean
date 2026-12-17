import Proofs.BlsG2Uncompress.RISCVCallerLayout
import Proofs.BlsG2Uncompress.RISCVEntireWalk
import Proofs.BlsG2Uncompress.RISCVWalkSchedule
import Proofs.HMACSHA256.BorrowedNative

set_option maxRecDepth 24000
set_option maxHeartbeats 920000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsG2Uncompress.ARM64 (readMemoryBytes)

variable {base : Addr} {s t a b u v : CPU} {high : Bool} {events : List (List Access)}


open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun CheckedSailImage)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc restricted_read8 restricted_scope restore_replay)
open Crypto.BlsFpSqrt.RISCV64.Standard (restore_poly restore_power)
open Crypto.BlsFpInverse.RISCV64.Standard (restore_enclosing EnclosingSail native_borrowed_enclosing widen_placement)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope)
open Crypto.ARM64.Imported (canExec_cells_eq read8_of_cell)

variable {sc : BorrowScope} {bytes : List (Array UInt8)}


open Crypto.Baseline (Region AccessEvent EnvironmentAccess)
open Crypto.BlsFp6Mul.RISCV64 (view_register)
open Crypto.BlsFpFromBytes.StandardRISCV64 (imageRegion constantRegion parserRegion radixRegion)

def wrapperArea (base : Addr) : Region := ⟨base, byteLength riscvInstructions + 2⟩
def twistArea (base : Addr) : Region := ⟨base + BitVec.ofNat 64 riscvTwistDelta, 96⟩

def parserShared (base p : Addr) : Prop :=
  (∃ i, (imageRegion (parserTarget base) i).Contains p) ∨
    (radixRegion (parserTarget base)).Contains p ∨ (parserRegion (parserTarget base)).Contains p ∨
    (constantRegion (parserTarget base)).Contains p

def rootShared (base p : Addr) : Prop :=
  (∃ i, (BlsFp2Sqrt.RISCV64.codeArea (rootPC base) i).Contains p) ∨
    BlsFp2Sqrt.RISCV64.constants (rootPC base) p

def signShared (base p : Addr) : Prop :=
  (∃ i, (BlsFp2SignBit.RISCV64.StandardCall.imageRegion (signPC base) i).Contains p) ∨
    (BlsFp2SignBit.RISCV64.StandardCall.constantPool (signPC base)).Contains p ∨
    (BlsFp2SignBit.RISCV64.StandardCall.childPool (signPC base)).Contains p

def arithmeticShared (base : Addr) (s : CPU) (p : Addr) : Prop :=
  let sq := {s with pc := base + BitVec.ofInt 64 riscvSquareDelta}
  let mul := {s with pc := base + BitVec.ofInt 64 riscvMulDelta}
  let add := {s with pc := base + BitVec.ofInt 64 riscvAddDelta}
  let neg := {s with pc := base + BitVec.ofInt 64 riscvNegDelta}
  (∃ i, (BlsFp2SquareStandard.RISCV64.extent sq i).Contains p) ∨
  (∃ op, (BlsFp2SquareStandard.RISCV64.constants sq op).Contains p) ∨
  (∃ i, (BlsFp2MulStandard.RISCV64.extent mul i).Contains p) ∨
  (∃ op, (BlsFp2MulStandard.RISCV64.constants mul op).Contains p) ∨
  (∃ i, (BlsFp2AddStandard.RISCV64.codeRegion add i).Contains p) ∨
  (BlsFp2AddStandard.RISCV64.constants add).Contains p ∨
  (∃ i, (BlsFp2NegStandard.RISCV64.codeRegion neg i).Contains p) ∨
  (BlsFp2NegStandard.RISCV64.constants neg).Contains p

def scope (base : Addr) (s : CPU) : BorrowScope where
  shared p := (callerInput s).Contains p ∨ (wrapperArea base).Contains p ∨
    (oneRegion base).Contains p ∨ (twistArea base).Contains p ∨ parserShared base p ∨
    arithmeticShared base s p ∨ rootShared base p ∨ signShared base p
  exclusive p := (callerStack s).Contains p ∨ (callerOutput s).Contains p

noncomputable def proofView (base : Addr) (s : CPU) := view (scope base s) s

structure Invocation (base : Addr) where
  cpu : CPU
  entry : cpu.pc = base
  returnAligned : (cpu.reg 1#5).toNat % 2 = 0
  separated : ∀ p, (scope base cpu).exclusive p → ¬(scope base cpu).shared p
  memory : CallerMemory (proofView base cpu)
  output : OutputWritable (proofView base cpu)
  wrapper : WrapperImage base (proofView base cpu)
  aligned : base.toNat % 2 = 0
  one : OneLiteral base (proofView base cpu)
  layout : CallerLayout base (proofView base cpu)

structure Invocation.Environment {base : Addr} (c : Invocation base) where
  schedule : MemorySchedule (scope base c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scope base c.cpu) (event tick state)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  ram : ∀ p, (scope base c.cpu).protected p → RAMWindow p 1

theorem TextImage.ready (code : WrapperImage base s) (aligned : base.toNat % 2 = 0) :
    WrapperReady base s := by
  have exec := (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp code.executable
  refine ⟨⟨code.loaded, ?_⟩, aligned, (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr ?_⟩
  · intro i hi
    have h : (s.mem.perm (base + BitVec.ofNat 64 i)).x = true := exec i (by omega)
    simp only [h, Bool.not_true, Bool.and_false]
  · intro i hi
    exact exec i (by omega)

theorem Invocation.start (c : Invocation base) : Nonempty (SerialStart base (proofView base c.cpu)) :=
  c.layout.start c.entry c.memory (TextImage.ready c.wrapper c.aligned) c.one c.output

theorem caller_view (sc : BorrowScope) (s : CPU) : callerBytes (view sc s) = callerBytes s := by
  simp only [callerBytes, readMemoryBytes, view_register, view_mem, restricted_read8]

theorem PairedInput.project (same : PairedInput s t) (base : Addr) :
    PairedInput (proofView base s) (proofView base t) :=
  ⟨⟨same.flow.pc, same.flow.regs⟩, by rw [proofView, proofView, caller_view, caller_view, same.bytes]⟩

theorem PairedInput.refl (s : CPU) : PairedInput s s := ⟨⟨rfl, fun _ _ => rfl⟩, rfl⟩

#print axioms TextImage.ready
#print axioms Invocation.start
#print axioms caller_view
#print axioms PairedInput.project
#print axioms PairedInput.refl

end Crypto.BlsG2Uncompress.RISCV64
