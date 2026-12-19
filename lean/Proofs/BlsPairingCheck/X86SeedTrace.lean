import Proofs.BlsPairingCheck.X86SeedStage

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.KzgBitReversal.X86_64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.X86_64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]
open Crypto.BlsMillerLoop.X86_64 (CanRead CanWrite)
open Crypto.BlsFp6Mul.X86_64 (Subset)

variable {start s t u : X86.Cpu} {auth : Authority} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : X86.Cpu} {rights : Authority}
open Crypto.BlsFp12CyclotomicPow.X86_64 (observations Grants)
open Crypto.KzgBitReversal.X86_64 (immediate)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)

variable {q : Probe} {j : Nat} {a : Word}
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.BlsFp12CyclotomicPow.X86_64 (clear)
open Crypto.BlsMiller (Allows)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsMillerLoop (OneAccess)
open Crypto.ARM64.Imported (caller_region_write)
open Crypto.Poly1305.X86_64 (saveWord)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)
open Crypto.BlsFp12Mul (values)
open Crypto.BlsFp12CyclotomicPow (oneValue)

variable {xs : List Pair} {answer : Bool}
open Crypto.BlsPairingCheck.Image
open Crypto.BlsMillerLoop.X86_64 (SeedBlock)
open Crypto.BlsFp12CyclotomicPow.ARM64 (initializeOne)
open Crypto.BlsMillerLoop (CopyAccess)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsFp12Conjugate.X86_64 (src dst)
open Crypto.BlsFp12CyclotomicPow.X86_64 (copyOneWord zeroWord)
open Crypto.BlsMillerLoop.X86_64 (relative_one)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsMillerLoop.X86_64 (limb_grants clear_grants zero_fill limb_copy)

open Crypto.AES128CTR.X86_64 (PublicRegisters)
open Crypto.Poly1305.X86_64 (loadWord execute_append)
open Crypto.BlsFp12CyclotomicPow.X86_64 (copy_one_effect)
open Crypto.BlsMillerLoop.X86_64 (zeros_public seed_append)

omit [FeatureProfile] in
theorem one_words_public (indices : List Nat) {s t : Cpu}
    (pc : s.rip = t.rip) (src : s.regs.get .rcx = t.regs.get .rcx)
    (dst : s.regs.get .rdx = t.regs.get .rdx) (base : s.regs.get .rbp = t.regs.get .rbp)
    (left : s.ms = none) (right : t.ms = none) :
    observations (indices.map copyOneWord).flatten s =
      observations (indices.map copyOneWord).flatten t ∧
    PublicRegisters [.rcx, .rdx, .rbp] (execute (indices.map copyOneWord).flatten s)
      (execute (indices.map copyOneWord).flatten t) := by
  induction indices generalizing s t with
  | nil =>
    refine ⟨rfl, ⟨pc, ?_⟩⟩
    intro r h
    simp at h
    rcases h with rfl | rfl | rfl
    · exact src
    · exact dst
    · exact base
  | cons n rest ih =>
    have pair : observations (copyOneWord n) s = observations (copyOneWord n) t := by
      simp only [copyOneWord, loadWord, saveWord, observations]
      rw [step_mov_reg_mem .q .rax _ left rfl, step_mov_reg_mem .q .rax _ right rfl]
      simp (config := {decide := true}) [observed, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
        fromReg, Ea.addr, Ea.offset, Regs.get_set_ne, pc, src, dst]
    simp only [List.map_cons, List.flatten_cons, seed_append, execute_append]
    have u := copy_one_effect s n left
    have v := copy_one_effect t n right
    obtain ⟨trace, final⟩ := ih (s := execute (copyOneWord n) s) (t := execute (copyOneWord n) t)
      (by rw [u, v, pc]) (by rw [u, v]; simpa (config := {decide := true}) [Regs.get_set_ne] using src)
      (by rw [u, v]; simpa (config := {decide := true}) [Regs.get_set_ne] using dst)
      (by rw [u, v]; simpa (config := {decide := true}) [Regs.get_set_ne] using base)
      (by rw [u]; exact left) (by rw [v]; exact right)
    exact ⟨congrArg₂ List.append pair trace, final⟩


attribute [local irreducible] limbStage clearStage

def oneStage (s : X86.Cpu) := clearStage (limbStage s)
def oneEvents (s : X86.Cpu) := limbEvents s ++ clearEvents (limbStage s)
def LimbProgress (s : X86.Cpu) := ∃ m, SeedBlock s (limbStage s) (11#64 + 46#64) m

structure SeedPublic (s t : X86.Cpu) : Prop where
  same : s.rip = t.rip
  stack : s.regs.get .rsp = t.regs.get .rsp
  output : seedDest s = seedDest t
  left : s.ms = none
  right : t.ms = none

omit [FeatureProfile] in
theorem SeedPublic.after {v : X86.Cpu} {n : Word} {m m' : Arm64.Memory} (h : SeedPublic s t)
    (p : SeedBlock s u n m) (q : SeedBlock t v n m') : SeedPublic u v :=
  ⟨p.pc.trans ((congrArg (· + n) h.same).trans q.pc.symm),
    p.stack.trans (h.stack.trans q.stack.symm),
    p.kept.rbp.trans (h.output.trans q.kept.rbp.symm),p.live,q.live⟩

omit [FeatureProfile] in
theorem SeedPublic.limb (h : SeedPublic s t) :
    limbEvents s = limbEvents t := by
  have front : observations limbSetup s = observations limbSetup t := by
    have pc := h.same
    have ls := h.left; have lt := h.right
    cases s
    cases t
    simp only at pc ls lt
    subst_vars
    rfl
  unfold limbEvents limbStart
  refine congrArg₂ List.append front ?_
  let p := s.rip - BitVec.ofNat 64 33
  have pa : s.rip = p + BitVec.ofNat 64 33 := by unfold p; rw [BitVec.sub_add_cancel]
  have pb := h.same.symm.trans pa
  obtain ⟨a,srca,dsta⟩ := prepare_limb s h.left p pa
  obtain ⟨b,srcb,dstb⟩ := prepare_limb t h.right p pb
  have k := h.after a b
  have se := srca.trans (srcb.symm)
  have de := dsta.trans (h.output.trans dstb.symm)
  exact (one_words_public (List.range 6) k.same se de k.output k.left k.right).1

omit [FeatureProfile] in
theorem SeedPublic.clear (h : SeedPublic s t) :
    clearEvents s = clearEvents t := by
  have front : observations clearSetup s = observations clearSetup t := by
    have pc := h.same
    have ls := h.left; have lt := h.right
    cases s
    cases t
    simp only at pc ls lt
    subst_vars
    rfl
  unfold clearEvents clearStart
  refine congrArg₂ List.append front ?_
  obtain ⟨a,dsta,zeroa⟩ := prepare_clear s h.left
  obtain ⟨b,dstb,zerob⟩ := prepare_clear t h.right
  have k := h.after a b
  have de := dsta.trans ((congrArg (· + 48#64) h.output).trans dstb.symm)
  exact zeros_public 66 k.same de k.left k.right zeroa zerob

omit [FeatureProfile] in
theorem SeedPublic.one (h : SeedPublic s t)
    (p : LimbProgress s) (q : LimbProgress t) :
    oneEvents s = oneEvents t := by
  obtain ⟨_,a⟩ := p
  obtain ⟨_,b⟩ := q
  exact congrArg₂ List.append (h.limb) ((h.after a b).clear)

omit [FeatureProfile] in
theorem init_length (s : X86.Cpu) : (oneEvents s).length = 148 := by
  rfl

#print axioms one_words_public
#print axioms SeedPublic.after
#print axioms SeedPublic.limb
#print axioms SeedPublic.clear
#print axioms SeedPublic.one
#print axioms init_length

end Crypto.BlsPairingCheck.X86_64
