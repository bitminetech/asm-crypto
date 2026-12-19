import Proofs.BlsPairingCheck.RISCVSeedStage

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.RISCV64 (CPU Instruction)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.RISCV64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)

variable {start s t u : Crypto.RISCV64.CPU} {sc : BorrowScope} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Crypto.RISCV64.CPU} {rc : BorrowScope}
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations)
open Crypto.RISCV64 (Width)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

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
open Crypto.BlsMillerLoop.RISCV64 (SeedBlock)
open Crypto.BlsFp12CyclotomicPow.ARM64 (initializeOne)
open Crypto.BlsMillerLoop (CopyAccess)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (copy_prefix zero_prefix loop loop_succ loopObservations
  ReadWindow WriteWindow word_copy_grants word_zero_grants)
open Crypto.BlsMiller.RISCV64 (read_window write_window)
open Crypto.BlsMillerLoop.RISCV64 (seed_copy seed_clear)
open Crypto.RISCV64 (Addr)

open Crypto.BlsFp12CyclotomicPow.RISCV64 (copy_public zeros_public)

attribute [local irreducible] limbStage clearStage

def oneStage (s : Crypto.RISCV64.CPU) := clearStage (limbStage s)
def oneEvents (s : Crypto.RISCV64.CPU) := limbEvents s ++ clearEvents (limbStage s)
def LimbProgress (s : Crypto.RISCV64.CPU) := ∃ m, SeedBlock s (limbStage s) (16#64 + 18#64) m

structure SeedPublic (s t : Crypto.RISCV64.CPU) : Prop where
  same : s.pc = t.pc
  stack : s.reg 2 = t.reg 2
  output : seedDest s = seedDest t

theorem SeedPublic.after {v : Crypto.RISCV64.CPU} {n : Word} {m m' : Arm64.Memory} (h : SeedPublic s t)
    (p : SeedBlock s u n m) (q : SeedBlock t v n m') : SeedPublic u v :=
  ⟨p.pc.trans ((congrArg (· + n) h.same).trans q.pc.symm),
    p.stack.trans (h.stack.trans q.stack.symm),
    p.kept.s18.trans (h.output.trans q.kept.s18.symm)⟩

theorem SeedPublic.limb (h : SeedPublic s t) :
    limbEvents s = limbEvents t := by
  have front : observations limbSetup s = observations limbSetup t := by
    simp (config := {decide := true}) [limbSetup,locate,observations,Op.step,scalar,
        Crypto.Poly1305.RISCV64.scalar,Op.accesses,Crypto.Poly1305.RISCV64.Op.step,
        Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
        Instruction.step,CPU.advance,CPU.put,h.same]
  unfold limbEvents limbStart
  refine congrArg₂ List.append (congrArg nativeEvents front) (congrArg nativeEvents ?_)
  let p := s.pc - BitVec.ofNat 64 44
  have pa : s.pc = p + BitVec.ofNat 64 44 := by unfold p; rw [BitVec.sub_add_cancel]
  have pb := h.same.symm.trans pa
  obtain ⟨a,srca,dsta,cnta⟩ := prepare_limb s p pa
  obtain ⟨b,srcb,dstb,cntb⟩ := prepare_limb t p pb
  have k := h.after a b
  have se := srca.trans (srcb.symm)
  have de := dsta.trans (h.output.trans dstb.symm)
  exact (copy_public 6 k.same se de (cnta.trans cntb.symm)).1

theorem SeedPublic.clear (h : SeedPublic s t) :
    clearEvents s = clearEvents t := by
  have front : observations clearSetup s = observations clearSetup t := by
    have pc := h.same

    cases s
    cases t
    simp only at pc
    subst_vars
    rfl
  unfold clearEvents clearStart
  refine congrArg₂ List.append (congrArg nativeEvents front) (congrArg nativeEvents ?_)
  obtain ⟨a,dsta,cnta⟩ := prepare_clear s
  obtain ⟨b,dstb,cntb⟩ := prepare_clear t
  have k := h.after a b
  have de := dsta.trans ((congrArg (· + 48#64) h.output).trans dstb.symm)
  exact (zeros_public 66 k.same de (cnta.trans cntb.symm)).1

theorem SeedPublic.one (h : SeedPublic s t)
    (p : LimbProgress s) (q : LimbProgress t) :
    oneEvents s = oneEvents t := by
  obtain ⟨_,a⟩ := p
  obtain ⟨_,b⟩ := q
  exact congrArg₂ List.append (h.limb) ((h.after a b).clear)

theorem init_length (s : Crypto.RISCV64.CPU) : (oneEvents s).length = 307 := by
  simp only [oneEvents,limbEvents,clearEvents,List.length_append,nativeEvents,List.length_map,
    BlsFp12CyclotomicPow.RISCV64.loopObservations_length]
  rfl

#print axioms SeedPublic.after
#print axioms SeedPublic.limb
#print axioms SeedPublic.clear
#print axioms SeedPublic.one
#print axioms init_length

end Crypto.BlsPairingCheck.RISCV64
