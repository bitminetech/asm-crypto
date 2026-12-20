import Proofs.BlsFastAggregateVerifyCached.X86InitPath

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Add.Standard.X86_64 (ReadWord WriteWord)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations replay_observes DataGrants)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)

private def Ordinary (i : Instr) : Prop :=
  ∀ s, Crypto.BlsFpNeg.X86_64.localAccesses s i = Crypto.Poly1305.X86_64.localAccesses s i ∧
    Crypto.BlsFpNeg.X86_64.localAccesses s i = Crypto.P256.PointMul.X86_64.observes s i

private theorem ordinary_init : ∀ i ∈ initCode, Ordinary i := by
  intro i h
  simp only [initCode,startX,startY,startZ,Crypto.BlsG1Mul.Standard.X86_64.copyOne,
    Crypto.BlsG1Mul.Standard.X86_64.copyOneLimb,Crypto.BlsG1Add.Standard.X86_64.fillZ,
    Crypto.BlsG1Add.Standard.X86_64.zeroLimb,List.cons_append,List.nil_append,List.mem_cons,
    List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> intro s <;> exact ⟨rfl,rfl⟩

private theorem transport (a : Authority) (ops : List Instr) (s : Cpu)
    (ord : ∀ i ∈ ops, Ordinary i) (g : Crypto.Poly1305.X86_64.DataGrants a ops s) :
    DataGrants a ops s ∧ observations ops s = parentTrace ops s := by
  induction ops generalizing s with
  | nil => exact ⟨trivial,rfl⟩
  | cons i ops ih =>
    obtain ⟨⟨data,d,safe⟩,tail⟩ := g
    have h := ord i List.mem_cons_self s
    obtain ⟨r,t⟩ := ih (step i s) (fun k f => ord k (List.mem_cons_of_mem _ f)) tail
    exact ⟨⟨⟨data,h.1.trans d,safe⟩,r⟩,by rw [observations,parentTrace,h.2,t]⟩

theorem init_path {fast : Bool} (s : Cpu) (base : Val) (pc : s.rip = base + 113#64) (live : s.ms = none)
    (g : InitSpace (s.regs.get .rsp) (base + 21576#64)) (a : Authority)
    (image : loaded (instructions fast) base s) (code : CodeAuthority (instructions fast) base a)
    (read : ∀ i : Fin 6, ReadWord a (base+21576#64+BitVec.ofNat 64 (8 * (i.val : Nat))))
    (w : ∀ i : Fin 18, WriteWord a (s.regs.get .rsp + BitVec.ofNat 64 (8 * i.val))) :
    LinkedReplay (profileWrapperFamily fast base) a s (parentTrace initCode s) (prepared s) := by
  obtain ⟨grants,trace⟩ := transport a _ s ordinary_init (init_grants s base pc live g a read w)
  have ok := (prepare_effect s base pc live g a w).2.2.2.1
  obtain ⟨ev,r⟩ := wrapper_replay_image (init_checked fast) pc image code grants
    (by rw [prepared_code]; exact ok)
  have path := profile_wrapper_linked r
  rw [replay_observes r,trace,prepared_code] at path
  exact path

#print axioms init_path

end Crypto.BlsFastAggregateVerifyCached.X86_64
