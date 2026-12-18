import Proofs.BlsSimpleSwu.X86PairedSerial

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.X86_64.Linked (Family)
open Crypto.X86_64 (platformState ReportedAccess)
open Crypto.BlsFp6Mul.X86_64 (Subset)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t u v : Cpu}
variable {site : CallSite} {off : Nat} {ev : List Event}

def images (fast : Bool) (base p : Val) : Prop :=
  (∃ (ι : Type) (f : Family ι), Piece fast base f ∧ ∃ (i : ι) (j : Nat),
    j < byteLength (f.bytes i) ∧ p = f.address i + BitVec.ofNat 64 j) ∨
  (letI : BlsSwuG.X86_64.FeatureProfile := ⟨fast⟩
   ∃ (s : Cpu), s.rip = CallSite.curveOne.target fast base ∧ ∃ (i : BlsSwuG.X86_64.Image) (j : Nat),
      j < byteLength i.bytes ∧ p = i.address s + BitVec.ofNat 64 j) ∨
  (letI : BlsFp2Sqrt.X86_64.SqrtBuild := ⟨fast⟩
   ∃ i, (BlsFp2Sqrt.X86_64.codeArea (CallSite.rootOne.target fast base) i).Contains p)

def literals (fast : Bool) (base : Val) (s : Cpu) (p : Val) : Prop :=
  let atSite := fun site => slots fast base site s
  let sign := CallSite.signU.target fast base
  (layout s).tableArea.Contains p ∨ (Region.mk (base + BitVec.ofNat 64 (oneDelta fast)) 48).Contains p ∨
  (∃ op, (BlsFp2SquareStandard.X86_64.poolRegion fast (atSite .squareU) op).Contains p) ∨
  (∃ op, (BlsFp2MulStandard.X86_64.poolRegion fast (atSite .scale) op).Contains p) ∨
  (BlsFp2AddStandard.X86_64.pool fast (CallSite.denom.target fast base)).Contains p ∨
  BlsFp2Inverse.X86_64.constants fast (CallSite.invZA.target fast base) p ∨
  (Region.mk (BlsFpAdd.X86_64.constantAddr (atSite .plusOne)) 48).Contains p ∨
  (BlsFp2NegStandard.X86_64.modulusTable (atSite .negB)).Contains p ∨
  (@BlsSwuG.X86_64.constants ⟨fast⟩ (atSite .curveOne) p) ∨
  (@BlsFp2Sqrt.X86_64.constants ⟨fast⟩ (CallSite.rootOne.target fast base) p) ∨
  (if fast then BlsFp2Sgn0.X86_64.ADX.constantPool sign else BlsFp2Sgn0.X86_64.constantPool sign).Contains p

def scope (fast : Bool) (base : Val) (s : Cpu) : BorrowScope where
  shared p := images fast base p ∨ literals fast base s p ∨
    (incoming s).Contains p ∨ (layout s).inputArea.Contains p
  exclusive p := (output s).Contains p ∨ (frame s).Contains p

structure Invocation (fast : Bool) (base : Val) extends Finishing fast base where
  permissions : ScopedAuthority (scope fast base cpu) authority
  separate : ∀ p, (scope fast base cpu).exclusive p → ¬(scope fast base cpu).shared p
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  inputAligned : (cpu.regs.get .rsi).toNat % 8 = 0
  outputAligned : (cpu.regs.get .rdi).toNat % 8 = 0

theorem scoped_subset {sc : BorrowScope} (h : ScopedAuthority sc ra) (sub : Subset rb ra) :
    ScopedAuthority sc rb :=
  ⟨fun p r => h.read p (sub.read p r),fun p w => h.write p (sub.write p w),fun p e => h.exec p (sub.exec p e)⟩

theorem Path.platform (path : Path fast base ra s ev t) : platformState t = platformState s := by
  induction path with
  | linked _ run => exact run.keeps_platform
  | curve _ _ run => exact @BlsSwuG.X86_64.Path.platform ⟨fast⟩ _ _ _ _ _ run
  | append _ _ h k => exact k.trans h

theorem Path.borrowed {sc : BorrowScope} (path : Path fast base ra s ev t) (perm : ScopedAuthority sc ra) :
    ∀ e ∈ ev, CallAccess sc (ReportedAccess e.1 e.2.1 e.2.2) := by
  induction path with
  | linked _ run => exact run.borrowed_accesses perm
  | curve _ sub run => exact @BlsSwuG.X86_64.Path.rights ⟨fast⟩ _ _ _ _ _ _ run (scoped_subset perm sub)
  | append _ _ h k =>
    intro e hit
    exact (List.mem_append.mp hit).elim (h e) (k e)

#print axioms scoped_subset
#print axioms Path.platform
#print axioms Path.borrowed

end Crypto.BlsSimpleSwu.X86_64
