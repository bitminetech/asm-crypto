import Proofs.X25519MulStandard.X86Entry
import Proofs.X25519MulStandard.X86StackProduct
import Proofs.Poly1305.X86Fragments
import Proofs.Poly1305.X86BlocksAccess

namespace Crypto.X25519.Mul.Standard.X86_64


open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.Poly1305.X86_64 (DataPermitted DataGrants localAccesses loadWord saveWord load_word_effect save_word_effect)
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.X25519.MulA24.X86_64 (mov add)

structure ProductPointers (before after : Cpu) : Prop where
  left : after.regs.get .rsi = before.regs.get .rsi
  right : after.regs.get .rcx = before.regs.get .rcx
  stack : after.regs.get .rsp = before.regs.get .rsp
  dest : after.regs.get .rdi = before.regs.get .rdi

def productForms : List Instr :=
  (List.range 4).map (fun k => loadWord .rax .rsi (BitVec.ofNat 64 (k * 8)) (if k = 0 then 3 else 4)) ++
  (List.range 4).map memoryMultiply ++
  (List.range 7).map (fun k => saveWord .rsp (BitVec.ofNat 64 (k * 8)) .r8 (if k = 0 then 4 else 5)) ++
  [saveWord .rsp 56 .r9 5, add .r8 .rax, adcRegister .r9 .rdx, adcZero .r10,
   mov .r8 .r9, mov .r9 .r10, zeroRegister .r10]

theorem product_covered : product.all (fun i => productForms.any (fun j => decide (i = j))) = true := by decide +kernel

def ProductAccess (s : Cpu) (a : DataAccess) : Prop :=
  (∃ k : Fin 4, a = ⟨false, s.regs.get .rsi + BitVec.ofNat 64 (k.val * 8), 8⟩) ∨
  (∃ k : Fin 4, a = ⟨false, s.regs.get .rcx + BitVec.ofNat 64 (k.val * 8), 8⟩) ∨
  (∃ k : Fin 8, a = ⟨true, s.regs.get .rsp + BitVec.ofNat 64 (k.val * 8), 8⟩)

structure ProductGrants (a : Authority) (s : Cpu) : Prop where
  left : ∀ k : Fin 4, DataPermitted a ⟨false, s.regs.get .rsi + BitVec.ofNat 64 (k.val * 8), 8⟩
  right : ∀ k : Fin 4, DataPermitted a ⟨false, s.regs.get .rcx + BitVec.ofNat 64 (k.val * 8), 8⟩
  stack : ∀ k : Fin 8, DataPermitted a ⟨true, s.regs.get .rsp + BitVec.ofNat 64 (k.val * 8), 8⟩

theorem ProductGrants.after {a : Authority} {s t : Cpu} (old : ProductGrants a s) (keep : ProductPointers s t) :
    ProductGrants a t := by
  constructor <;> intro i
  · rw [keep.left]; exact old.left i
  · rw [keep.right]; exact old.right i
  · rw [keep.stack]; exact old.stack i

theorem ProductGrants.permits {a : Authority} {s : Cpu} (g : ProductGrants a s) {seen : DataAccess}
    (inRange : ProductAccess s seen) : DataPermitted a seen := by
  rcases inRange with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
  exacts [g.left i, g.right i, g.stack i]

private theorem load_accesses (s : Cpu) (offset : Val) (width : Nat) :
    localAccesses s (loadWord .rax .rsi offset width) =
      some [⟨false, s.regs.get .rsi + offset, 8⟩] := by
  simp [loadWord, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset, BitVec.add_comm]

private theorem multiply_accesses (s : Cpu) (k : Nat) :
    localAccesses s (memoryMultiply k) =
      some [⟨false, s.regs.get .rcx + BitVec.ofNat 64 (k * 8), 8⟩] := by
  simp [memoryMultiply, localAccesses, Operand.locked, fromReg, Ea.addr, Ea.offset, BitVec.add_comm]

private theorem store_accesses (s : Cpu) (offset : Val) (width : Nat) (r : GPR) :
    localAccesses s (saveWord .rsp offset r width) =
      some [⟨true, s.regs.get .rsp + offset, 8⟩] := by
  simp [saveWord, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset, BitVec.add_comm]

private theorem singleton_product {s : Cpu} {i : Instr} {a : DataAccess}
    (access : localAccesses s i = some [a]) (inRange : ProductAccess s a) :
    ∃ seen, localAccesses s i = some seen ∧ ∀ v ∈ seen, ProductAccess s v :=
  ⟨[a], access, fun v present => (List.mem_singleton.mp present).symm ▸ inRange⟩

set_option maxRecDepth 8192 in
theorem access_rule (s : Cpu) (i : Instr) (shape : i ∈ productForms) :
    ∃ seen, localAccesses s i = some seen ∧ ∀ v ∈ seen, ProductAccess s v := by
  simp only [productForms, List.mem_append, List.mem_map, List.mem_range] at shape
  rcases shape with ((⟨k,hk,rfl⟩ | ⟨k,hk,rfl⟩) | ⟨k,hk,rfl⟩) | other
  · exact singleton_product (load_accesses s _ _) (.inl ⟨⟨k,hk⟩,rfl⟩)
  · exact singleton_product (multiply_accesses s _) (.inr (.inl ⟨⟨k,hk⟩,rfl⟩))
  · exact singleton_product (store_accesses s _ _ _) (.inr (.inr ⟨⟨k,by omega⟩,rfl⟩))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at other
    rcases other with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact singleton_product (store_accesses s _ _ _) (.inr (.inr ⟨7,rfl⟩))
    all_goals exact ⟨[], rfl, by simp⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem product_step (s : Cpu) (i : Instr) (shape : i ∈ productForms) (live : s.ms = none) :
    ProductPointers s (step i s) ∧ (step i s).ms = none := by
  simp only [productForms, List.mem_append, List.mem_map, List.mem_range] at shape
  rcases shape with ((⟨k,_,rfl⟩ | ⟨k,_,rfl⟩) | ⟨k,_,rfl⟩) | other
  · rw [load_word_effect _ _ _ _ _ live]
    exact ⟨⟨rfl,rfl,rfl,rfl⟩,live⟩
  · rw [step_column_multiply _ _ live]
    exact ⟨⟨rfl,rfl,rfl,rfl⟩,live⟩
  · rw [save_word_effect _ _ _ _ _ live]
    exact ⟨⟨rfl,rfl,rfl,rfl⟩,live⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at other
    rcases other with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [save_word_effect _ _ _ _ _ live]
      exact ⟨⟨rfl,rfl,rfl,rfl⟩,live⟩
    · rw [add, Crypto.Poly1305.X86_64.step_add_operand _ _ _ _ live (by rfl)]
      exact ⟨⟨rfl,rfl,rfl,rfl⟩,live⟩
    · rw [adcRegister, Crypto.Poly1305.X86_64.step_adc_operand _ _ _ _ live (by rfl)]
      exact ⟨⟨rfl,rfl,rfl,rfl⟩,live⟩
    · rw [adcZero, Crypto.Poly1305.X86_64.step_adc_operand _ _ _ _ live (by rfl)]
      exact ⟨⟨rfl,rfl,rfl,rfl⟩,live⟩
    · rw [step_move _ _ _ live]
      exact ⟨⟨rfl,rfl,rfl,rfl⟩,live⟩
    · rw [step_move _ _ _ live]
      exact ⟨⟨rfl,rfl,rfl,rfl⟩,live⟩
    · obtain ⟨regs, _, active, _⟩ := step_clear s .r10 live
      refine ⟨⟨?_,?_,?_,?_⟩,active⟩ <;> rw [regs] <;> rfl

theorem product_grants {a : Authority} (s : Cpu) (live : s.ms = none) (grants : ProductGrants a s) :
    DataGrants a product s := by
  have aux (ops : List Instr) (covered : ∀ i ∈ ops, i ∈ productForms) (t : Cpu)
      (active : t.ms = none) (permission : ProductGrants a t) : DataGrants a ops t := by
    induction ops generalizing t with
    | nil => trivial
    | cons i tail ih =>
      have hit := covered i List.mem_cons_self
      obtain ⟨events, observed, location⟩ := access_rule t i hit
      obtain ⟨after, ready⟩ := product_step t i hit active
      exact ⟨⟨events, observed, fun v hv => permission.permits (location v hv)⟩,
        ih (fun j hj => covered j (List.mem_cons_of_mem _ hj)) _ ready (permission.after after)⟩
  apply aux product _ s live grants
  intro i hi
  obtain ⟨j, hit, eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp product_covered i hi)
  exact (of_decide_eq_true eq).symm ▸ hit

end Crypto.X25519.Mul.Standard.X86_64
