import Proofs.HKDFSHA256.X86ExpandHeaderCode
import Proofs.HKDFSHA256.GraftMemory

namespace Crypto.HKDFSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Baseline
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.HMACSHA256.X86_64 (routineAddress LinkedExecution RangeReady rangeStates
  rangeAddresses rangeEvents range_ready_of_events linked_ready_range_executes localBodies localAccesses
  ReadWord WriteWord word_rights load_word)
open scoped Crypto.HMACSHA256.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 5800000

def previousPair (i : Nat) : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := BitVec.ofNat 64 (64 + 8 * i)}), 5⟩,
   ⟨.mov .q (.mem {base := some .r12, disp := BitVec.ofNat 64 (96 + 8 * i)}) (.reg .rax), 5⟩]

def previousPrefix (n : Nat) : List Instr := (List.range n).flatMap previousPair

def previousLea : Instr := ⟨.lea .q .rdi {base := some .r12, disp := 32#64}, 5⟩

def previousState (s : Cpu) : Cpu := X86.run previousCode s

private theorem prefix_succ (n : Nat) : previousPrefix (n + 1) = previousPrefix n ++ previousPair n := by
  simp only [previousPrefix, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

private theorem pair_effect (s : Cpu) (n : Nat) (live : s.ms = none) :
    X86.run (previousPair n) s =
      let x := s.mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 (64 + 8 * n))
      {s with
        regs := s.regs.set .rax x
        mem := s.mem.writeSize .q (s.regs.get .r12 + BitVec.ofNat 64 (96 + 8 * n)) x
        rip := s.rip + 10#64} := by
  simp (config := {decide := true}) only [previousPair, X86.run, List.foldl_cons, List.foldl_nil, live,
    load_word, store_reg, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]
  rfl

private structure PreviousPrefix (s out : Cpu) (dst : Region) (words : Nat) : Prop where
  memory : byteView out.mem =
    writeWords (byteView s.mem) dst.base (graftWords (byteView s.mem) (s.regs.get .rsp + 64#64)) words
  regs : ∀ r : GPR, r ≠ .rax → out.regs.get r = s.regs.get r
  live : out.ms = s.ms
  df : out.flags.df = s.flags.df
  pc : out.rip = s.rip + BitVec.ofNat 64 (10 * words)

private theorem previous_prefix (s : Cpu) (dest : Region) (valid : dest.Valid) (size : dest.bytes = 32)
    (address : dest.base = s.regs.get .r12 + 96#64)
    (apart : ∀ i : Fin 32, ¬ dest.Contains (s.regs.get .rsp + 64#64 + BitVec.ofNat 64 i.val))
    (live : s.ms = none) (n : Nat) (bound : n ≤ 4) :
    PreviousPrefix s (X86.run (previousPrefix n) s) dest n := by
  induction n with
  | zero => exact ⟨rfl, fun _ _ => rfl, rfl, rfl, by simp [previousPrefix, X86.run]⟩
  | succ n ih =>
    let mid := X86.run (previousPrefix n) s
    have front := ih (by omega)
    let source := s.regs.get .rsp + 64#64
    have src : mid.regs.get .rsp = s.regs.get .rsp := front.regs _ (by decide)
    have ptr : mid.regs.get .r12 = s.regs.get .r12 := front.regs _ (by decide)
    have sourceWord : mid.mem.readSize .q (mid.regs.get .rsp + BitVec.ofNat 64 (64 + 8 * n)) =
        graftWords (byteView s.mem) source n := by
      rw [src, BitVec.ofNat_add, ← BitVec.add_assoc, byteView_read64, front.memory]
      exact graft_read _ source dest valid size apart (by omega) n (by omega)
    have dst : mid.regs.get .r12 + BitVec.ofNat 64 (96 + 8 * n) = dest.base + BitVec.ofNat 64 (8 * n) := by
      rw [ptr, address, BitVec.ofNat_add, BitVec.add_assoc]
    have model : X86.run (previousPrefix (n + 1)) s = X86.run (previousPair n) mid := by
      simp only [prefix_succ, X86.run, List.foldl_append, mid]
    rw [model, pair_effect mid n (front.live.trans live)]
    refine ⟨?_, ?_, front.live, front.df, ?_⟩
    · have contents : byteView mid.mem =
          writeWords (byteView s.mem) dest.base (graftWords (byteView s.mem) source) n := front.memory
      simp only [byteView_write64, dst, sourceWord, contents, source, writeWords]
    · intro r away
      simp only [Regs.get_set_ne _ _ _ _ away.symm]
      exact front.regs r away
    · have pc : mid.rip = s.rip + BitVec.ofNat 64 (10 * n) := front.pc
      simp only [pc, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]

theorem previous_effect (s : Cpu) (dest : Region) (valid : dest.Valid) (size : dest.bytes = 32)
    (address : dest.base = s.regs.get .r12 + 96#64)
    (apart : ∀ i : Fin 32, ¬ dest.Contains (s.regs.get .rsp + 64#64 + BitVec.ofNat 64 i.val))
    (live : s.ms = none) :
    let out := previousState s
    out.rip = s.rip + 45#64 ∧ out.ms = s.ms ∧ out.flags.df = s.flags.df ∧
      out.regs.get .rdi = s.regs.get .r12 + 32#64 ∧
      (∀ r : GPR, r ≠ .rax → r ≠ .rdi → out.regs.get r = s.regs.get r) ∧
      (∀ i : Fin 32, out.mem.read (dest.base + BitVec.ofNat 64 i.val) =
        s.mem.read (s.regs.get .rsp + 64#64 + BitVec.ofNat 64 i.val)) ∧
      MemoryFrame dest.Contains (byteView s.mem) (byteView out.mem) := by
  let mid := X86.run (previousPrefix 4) s
  have prefixFacts := previous_prefix s dest valid size address apart live 4 (by decide)
  have out : previousState s = X86.step previousLea mid := by
    unfold previousState
    change X86.run (previousPrefix 4 ++ [previousLea]) s = _
    simp only [X86.run, List.foldl_append, List.foldl_cons, List.foldl_nil, mid]
  dsimp only
  rw [out]
  unfold previousLea
  rw [lea_reg mid .rdi .r12 32#64 5 (prefixFacts.live.trans live)]
  refine ⟨?_, prefixFacts.live, prefixFacts.df, ?_, ?_, ?_, ?_⟩
  · rw [prefixFacts.pc, BitVec.add_assoc]
    rfl
  · have r12 : mid.regs.get .r12 = s.regs.get .r12 := prefixFacts.regs .r12 (by decide)
    rw [Regs.get_set_same, r12]
  · intro r noA noD
    simp only [Regs.get_set_ne _ _ _ _ noD.symm]
    exact prefixFacts.regs r noA
  · intro i
    change (byteView mid.mem).read8 (dest.base + BitVec.ofNat 64 i.val) = _
    rw [prefixFacts.memory]
    exact graft_byte (byteView s.mem) (s.regs.get .rsp + 64#64) dest.base i
  · change MemoryFrame dest.Contains (byteView s.mem) (byteView mid.mem)
    rw [prefixFacts.memory]
    exact graft_frame _ _ _ valid size (by decide)

theorem previous_fetched {base : Val} {au : Authority} (s : Cpu)
    (pc : s.rip = routineAddress base expand + 0xf2#64) (live : s.ms = none) (df : s.flags.df = false)
    (image : expand.Loaded (routineAddress base expand) s.mem.read) (text : ExpandTextRights base au)
    (read : ∀ i : Fin 4, ReadWord au (s.regs.get .rsp + BitVec.ofNat 64 (64 + 8 * i.val)))
    (write : ∀ i : Fin 4, WriteWord au (s.regs.get .r12 + BitVec.ofNat 64 (96 + 8 * i.val))) :
    LinkedExecution base au s (rangeEvents previousCode s) (previousState s) := by
  have index : List.range 4 = [0,1,2,3] := by decide
  have ready : RangeReady expand base au 0xf2 s previousCode := by
    refine range_ready_of_events previous_decoded (by decide +kernel) (by decide +kernel) ?_
      (fun j hj => ⟨(text j hj).1, (text j hj).2.1⟩) ?_ ?_ ?_
    · simp only [previousCode, index, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append]
      hmac_x86_known
    · simp only [previousCode, index, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
        rangeStates, rangeAddresses, List.map_cons, List.map_nil, load_word, store_reg, live, pc, BitVec.add_assoc]
    · simp [previousCode, index, rangeStates, load_word, store_reg, live, df]
    · intro e observed access seen p hit
      have together := And.intro observed seen
      simp (config := {decide := true}) only [previousCode, index, List.flatMap_cons, List.flatMap_nil,
        rangeEvents, localAccesses, dataAccesses, operandAccess, Ea.addr, Ea.offset, live,
        load_word, store_reg, Regs.get_set_ne, List.cons_append, List.nil_append, List.append_nil,
        Option.getD_some, List.mem_cons, List.not_mem_nil, Bool.false_eq_true, if_false, or_false] at together
      rcases together with ⟨found | found | found | found | found | found | found | found | found, seen⟩ <;> rw [found] at seen
      all_goals try exact False.elim (List.not_mem_nil seen)
      all_goals obtain rfl := List.mem_singleton.mp seen
      all_goals
        first
        | (apply word_rights au false _ (read ⟨0, by decide⟩) p; simpa only [Size.bytes, show (0 : Val) = 0#64 from rfl, BitVec.add_zero] using hit)
        | (apply word_rights au true _ (write ⟨0, by decide⟩) p; simpa only [Size.bytes, show (0 : Val) = 0#64 from rfl, BitVec.add_zero] using hit)
        | (apply word_rights au false _ (read ⟨1, by decide⟩) p; simpa only [Size.bytes, show (0 : Val) = 0#64 from rfl, BitVec.add_zero] using hit)
        | (apply word_rights au true _ (write ⟨1, by decide⟩) p; simpa only [Size.bytes, show (0 : Val) = 0#64 from rfl, BitVec.add_zero] using hit)
        | (apply word_rights au false _ (read ⟨2, by decide⟩) p; simpa only [Size.bytes, show (0 : Val) = 0#64 from rfl, BitVec.add_zero] using hit)
        | (apply word_rights au true _ (write ⟨2, by decide⟩) p; simpa only [Size.bytes, show (0 : Val) = 0#64 from rfl, BitVec.add_zero] using hit)
        | (apply word_rights au false _ (read ⟨3, by decide⟩) p; simpa only [Size.bytes, show (0 : Val) = 0#64 from rfl, BitVec.add_zero] using hit)
        | (apply word_rights au true _ (write ⟨3, by decide⟩) p; simpa only [Size.bytes, show (0 : Val) = 0#64 from rfl, BitVec.add_zero] using hit)
  exact linked_ready_range_executes expand base au 0xf2 s previousCode (by simp [localBodies]) image
    (fun j hj => (text j hj).2.2) ready

end Crypto.HKDFSHA256.X86_64
