import Proofs.BlsMillerLoop.X86SeedBlocks

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte Event byteView byteView_read)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell DataAccess)
open Crypto.BlsFp12Conjugate (copiedRegion copied_outside slice_valid slice_inside)
open Crypto.BlsFp12Conjugate.X86_64 (src dst)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append loadWord saveWord)
open Crypto.BlsFp12CyclotomicPow.X86_64 (copyOneWord copy_one_effect zeroWord zero_word zero_prefix
  observed Grants)

theorem joined (a : Authority) (front back : List Instr) (s : Cpu) :
    Grants a (front ++ back) s ↔ Grants a front s ∧ Grants a back (execute front s) := by
  induction front generalizing s with
  | nil => simp [Grants, execute]
  | cons i is ih => simp only [List.cons_append, Grants, ih, execute, List.foldl_cons, and_assoc]

theorem copy_one_grants (a : Authority) (s : Cpu) (i : Nat) (live : s.ms = none)
    (read : ∀ j < 8, canonical (src s + BitVec.ofNat 64 (8 * i + j)) = true ∧
      a.readable (src s + BitVec.ofNat 64 (8 * i + j)))
    (write : ∀ j < 8, canonical (dst s + BitVec.ofNat 64 (8 * i + j)) = true ∧
      a.writable (dst s + BitVec.ofNat 64 (8 * i + j))) :
    Grants a (copyOneWord i) s := by
  let off := BitVec.ofNat 64 (8 * i)
  let width := if i = 0 then 3 else 4
  let mid := X86.step (loadWord .rax .rcx off width) s
  have dstEq : mid.regs.get .rdx = dst s := by
    unfold mid loadWord
    rw [step_mov_reg_mem .q .rax _ live rfl]
    simp (config := {decide := true}) [dst, Regs.get_set_ne]
  change Grants a [loadWord .rax .rcx off width, saveWord .rdx off .rax width] s
  refine ⟨⟨[⟨false, src s + off, 8⟩], ?_, ?_⟩, ⟨[⟨true, dst s + off, 8⟩], ?_, ?_⟩, trivial⟩
  · simp [observed, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, loadWord,
      Crypto.ChaCha20.X86_64.fromReg, src, Ea.addr, Ea.offset]
  · intro access belongs p hit
    obtain rfl := List.mem_singleton.mp belongs
    obtain ⟨j, fits, rfl⟩ := hit
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact read j fits
  · change observed mid (saveWord .rdx off .rax width) = _
    simp [observed, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, saveWord,
      Crypto.ChaCha20.X86_64.fromReg, dstEq, Ea.addr, Ea.offset]
  · intro access belongs p hit
    obtain rfl := List.mem_singleton.mp belongs
    obtain ⟨j, fits, rfl⟩ := hit
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact write j fits

theorem copies_grants (a : Authority) (s : Cpu) (live : s.ms = none) (n : Nat)
    (read : ∀ i < n, ∀ j < 8, canonical (src s + BitVec.ofNat 64 (8 * i + j)) = true ∧
      a.readable (src s + BitVec.ofNat 64 (8 * i + j)))
    (write : ∀ i < n, ∀ j < 8, canonical (dst s + BitVec.ofNat 64 (8 * i + j)) = true ∧
      a.writable (dst s + BitVec.ofNat 64 (8 * i + j))) :
    Grants a ((List.range n).map copyOneWord).flatten s := by
  induction n with
  | zero => trivial
  | succ n ih =>
    let mid := execute ((List.range n).map copyOneWord).flatten s
    have frames :
        src mid = src s ∧ dst mid = dst s ∧ mid.ms = none := by
      clear ih read write
      induction n with
      | zero => exact ⟨rfl, rfl, live⟩
      | succ m ih =>
        unfold mid
        simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
          List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, execute_append]
        let t := execute ((List.range m).map copyOneWord).flatten s
        have same := copy_one_effect t m ih.2.2
        change src (execute (copyOneWord m) t) = _ ∧ dst (execute (copyOneWord m) t) = _ ∧
          (execute (copyOneWord m) t).ms = _
        rw [same]
        exact ⟨by simpa (config := {decide := true}) [src, Regs.get_set_ne] using ih.1,
          by simpa (config := {decide := true}) [dst, Regs.get_set_ne] using ih.2.1, ih.2.2⟩
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
      List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
    apply (joined a _ _ s).mpr
    exact ⟨ih (fun i hi => read i (by omega)) (fun i hi => write i (by omega)),
      copy_one_grants a mid n frames.2.2 (by rw [frames.1]; exact read n (by omega))
        (by rw [frames.2.1]; exact write n (by omega))⟩

theorem word_next (p : Val) (i j : Nat) :
    p + 8#64 + BitVec.ofNat 64 (8 * i + j) = p + BitVec.ofNat 64 (8 * (i + 1) + j) := by
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
  congr 2
  omega

theorem zeros_grants (a : Authority) (s : Cpu) (live : s.ms = none)
    (zero : s.regs.get .rax = 0#64) (n : Nat)
    (write : ∀ i < n, ∀ j < 8, canonical (s.regs.get .rcx + BitVec.ofNat 64 (8 * i + j)) = true ∧
      a.writable (s.regs.get .rcx + BitVec.ofNat 64 (8 * i + j))) :
    Grants a (List.replicate n zeroWord).flatten s := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons]
    apply (joined a _ _ s).mpr
    refine ⟨⟨⟨[⟨true, s.regs.get .rcx, 8⟩], ?_, ?_⟩, ⟨[], rfl, by simp⟩, trivial⟩, ?_⟩
    · simp [observed, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, saveWord,
        Crypto.ChaCha20.X86_64.fromReg, Ea.addr, Ea.offset]
    · intro access member p hit
      obtain rfl := List.mem_singleton.mp member
      obtain ⟨j, fits, rfl⟩ := hit
      simpa using write 0 (by omega) j fits
    · rw [zero_word s live zero]
      apply ih _ (by exact live) (by simpa (config := {decide := true}) [Regs.get_set_ne] using zero)
      intro i hi j hj
      simp only [Regs.get_set_same]
      rw [word_next]
      exact write (i + 1) (by omega) j hj


abbrev CanRead (a : Authority) (p : Val) := canonical p = true ∧ a.readable p
abbrev CanWrite (a : Authority) (p : Val) := canonical p = true ∧ a.writable p

theorem limb_grants {a : Authority} {s : Cpu} (live : s.ms = none)
    (g : CopyAccess (CanRead a) (CanWrite a) (dst s) (src s) 6) :
    Grants a ((List.range 6).map copyOneWord).flatten s := by
  apply copies_grants _ _ live
  · exact fun i hi j hj => g.reads _ (caller_region_contains_offset _ g.source (8 * i + j)
      (by change _ < 8 * 6;omega))
  · exact fun i hi j hj => g.writes _ (caller_region_contains_offset _ g.dest (8 * i + j)
      (by change _ < 8 * 6;omega))

theorem clear_grants {a : Authority} {s : Cpu} (live : s.ms = none)
    (zero : s.regs.get .rax = 0#64) (n : Nat) (v : (copiedRegion (s.regs.get .rcx) n).Valid)
    (wr : BlsMiller.Allows (CanWrite a) (copiedRegion (s.regs.get .rcx) n)) :
    Grants a (List.replicate n zeroWord).flatten s :=
  zeros_grants a s live zero n fun i hi j hj =>
    wr _ (caller_region_contains_offset _ v (8 * i + j) (by change _ < 8 * n;omega))

#print axioms joined
#print axioms copy_one_grants
#print axioms copies_grants
#print axioms word_next
#print axioms zeros_grants
#print axioms limb_grants
#print axioms clear_grants

end Crypto.BlsMillerLoop.X86_64
