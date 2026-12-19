import Proofs.BlsPairingCheck.ARMSeedStage

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.ARM64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)

variable {start s t u : Arm64.State} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Arm64.State}
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Arm64 (Instr)
open Crypto.ARM64.Imported (instructionObservation dataAccesses addWithCarry64_sub)
open Arm64

variable {q : Probe} {j : Nat} {a : Word}
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.BlsMiller (Allows)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsMillerLoop (OneAccess)
open Crypto.ARM64.Imported (caller_region_write)
open Crypto.BlsFp12Mul (values)
open Crypto.BlsFp12CyclotomicPow (oneValue)

variable {xs : List Pair} {answer : Bool}
open Crypto.BlsPairingCheck.Image
open Crypto.BlsMillerLoop.ARM64 (SeedBlock)
open Crypto.BlsFp12CyclotomicPow.ARM64 (initializeOne)
open Crypto.BlsMillerLoop (CopyAccess)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Crypto.BlsFp12CyclotomicPow.ARM64 (pairCopy zeroPair)
open Crypto.BlsG1Neg.ARM64 (pairEventsSeries)
open Crypto.BlsFp12CyclotomicPow.ARM64 (writeZeroEvents)
open Crypto.BlsMillerLoop.ARM64 (paired_copy paired_zero pair_events clear_events)


attribute [local irreducible] limbStage clearStage

def oneStage (s : Arm64.State) := clearStage (limbStage s)
def oneEvents (s : Arm64.State) := limbEvents s ++ clearEvents (limbStage s)
def LimbProgress (s : Arm64.State) := ∃ m, SeedBlock s (limbStage s) (12#64 + 24#64) m

structure SeedPublic (s t : Arm64.State) : Prop where
  same : s.pc = t.pc
  stack : s.sp = t.sp
  output : seedDest s = seedDest t

theorem SeedPublic.after {v : Arm64.State} {n : Word} {m m' : Arm64.Memory} (h : SeedPublic s t)
    (p : SeedBlock s u n m) (q : SeedBlock t v n m') : SeedPublic u v :=
  ⟨p.pc.trans ((congrArg (· + n) h.same).trans q.pc.symm),
    p.stack.trans (h.stack.trans q.stack.symm),
    p.kept.x20.trans (h.output.trans q.kept.x20.symm)⟩

theorem SeedPublic.limb (h : SeedPublic s t) :
    limbEvents s = limbEvents t := by
  have front : decodedEvents limbSetup s = decodedEvents limbSetup t := by
    have pc := h.same
    have sp := h.stack
    cases s
    cases t
    simp only at pc sp
    subst_vars
    rfl
  unfold limbEvents limbStart
  refine congrArg₂ List.append front ?_
  let p := s.pc - BitVec.ofNat 64 52
  have pa : s.pc = p + BitVec.ofNat 64 52 := by unfold p; rw [BitVec.sub_add_cancel]
  have pb := h.same.symm.trans pa
  obtain ⟨a,srca,dsta⟩ := prepare_limb s p pa
  obtain ⟨b,srcb,dstb⟩ := prepare_limb t p pb
  have k := h.after a b
  have se := srca.trans (srcb.symm)
  have de := dsta.trans (h.output.trans dstb.symm)
  rw [k.same,k.stack,se,de]

theorem SeedPublic.clear (h : SeedPublic s t) :
    clearEvents s = clearEvents t := by
  have front : decodedEvents clearSetup s = decodedEvents clearSetup t := by
    have pc := h.same
    have sp := h.stack
    cases s
    cases t
    simp only at pc sp
    subst_vars
    rfl
  unfold clearEvents clearStart
  refine congrArg₂ List.append front ?_
  obtain ⟨a,dsta⟩ := prepare_clear s
  obtain ⟨b,dstb⟩ := prepare_clear t
  have k := h.after a b
  have de := dsta.trans ((congrArg (· + 48#64) h.output).trans dstb.symm)
  rw [k.same,k.stack,de]

theorem SeedPublic.one (h : SeedPublic s t)
    (p : LimbProgress s) (q : LimbProgress t) :
    oneEvents s = oneEvents t := by
  obtain ⟨_,a⟩ := p
  obtain ⟨_,b⟩ := q
  exact congrArg₂ List.append (h.limb) ((h.after a b).clear)

theorem init_length (s : Arm64.State) : (oneEvents s).length = 43 := by
  rfl

#print axioms SeedPublic.after
#print axioms SeedPublic.limb
#print axioms SeedPublic.clear
#print axioms SeedPublic.one
#print axioms init_length

end Crypto.BlsPairingCheck.ARM64
