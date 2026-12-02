import Proofs.AES128CTR.X86Counter
import Proofs.AES128CTR.X86Fragments
import Proofs.AES128CTR.CounterEncoding
import Proofs.Poly1305.X86BlocksAccess
import Proofs.Poly1305.X86MacFragments
import Proofs.X86_64.Memory64
import X86.Theorems

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect move move_effect)
open Crypto.Baseline (Authority)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.Poly1305.X86_64 (DataPermitted)

private def counterLoad (r : GPR) (offset : Val) (size : Nat) : Instr :=
  loadWord r .rsi offset size

private def counterReverse (r : GPR) : Instr := ⟨.bswap .q r, 3⟩

def loadCounterCode : List Instr :=
  [counterLoad .r14 0 3, counterReverse .r14, counterLoad .r15 8 4, counterReverse .r15]

private def counterStage (r : GPR) (offset : Val) (size : Nat) : List Instr :=
  [move .rax r, counterReverse .rax,
    ⟨.mov .q (.mem {base := some .rsp, index := some .rcx, disp := offset}) (.reg .rax), size⟩]

def storeCounterCode : List Instr := counterStage .r14 0 4 ++ counterStage .r15 8 5

theorem counter_io_bound :
    ((ctrXorInstructions.drop 12).take 4).mapM decodeChunk = some loadCounterCode ∧
      ((ctrXorInstructions.drop 19).take 6).mapM decodeChunk = some storeCounterCode := by
  decide +kernel

private theorem reverse_word (value : Val) : Value.bswap .q value = Arm64.rev64 value := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Value.bswap, Value.byteRev, Value.trunc_q, Size.bytes, List.range_succ, List.foldl_append,
    List.foldl_cons, List.foldl_nil, Arm64.rev64]
  interval_cases i <;> simp (config := {decide := true})
  all_goals
    simp only [← BitVec.getLsbD_eq_getElem]
    repeat' first | rw [BitVec.getLsbD_append] | rw [BitVec.getLsbD_extractLsb']
    simp (config := {decide := true})

private theorem reverse_effect (s : Cpu) (r : GPR) (live : s.ms = none) :
    step (counterReverse r) s = { s with regs := s.regs.set r (Arm64.rev64 (s.regs.get r)), rip := s.rip + 3#64 } := by
  simp [counterReverse, step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setReg, Cpu.getReg, reverse_word]

theorem load_counter_effect (s : Cpu) (live : s.ms = none) :
    let out := execute loadCounterCode s
    counterRegisters out = readCounter (byteView s.mem) (s.regs.get .rsi) ∧ out.mem = s.mem ∧
      out.rip = s.rip + 13#64 ∧ out.ms = none ∧ out.regs.get .rsp = s.regs.get .rsp := by
  simp only [loadCounterCode, counterLoad, execute, List.foldl_cons, List.foldl_nil]
  simp (config := {decide := true}) only [load_word_effect, reverse_effect, live, counterRegisters, readCounter,
    Regs.get_set_same, Regs.get_set_ne, reduceCtorEq, not_false_eq_true, BitVec.add_assoc, BitVec.reduceAdd,
    BitVec.add_zero, byteView_read64, BitVec.ofNat_eq_ofNat, true_and, and_self]

theorem load_counter_preserved (s : Cpu) (live : s.ms = none) (r : GPR)
    (a : r ≠ .r14) (b : r ≠ .r15) : (execute loadCounterCode s).regs.get r = s.regs.get r := by
  simp only [loadCounterCode, counterLoad, execute, List.foldl_cons, List.foldl_nil]
  simp only [load_word_effect, reverse_effect, live,
    Regs.get_set_ne _ _ _ _ a.symm, Regs.get_set_ne _ _ _ _ b.symm]

def counterDestination (s : Cpu) : Val := s.regs.get .rsp + s.regs.get .rcx

private theorem store_word (s : Cpu) (off : Val) (size : Nat) (live : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, index := some .rcx, disp := off}) (.reg .rax), size⟩ s =
      { s with
        mem := s.mem.writeSize .q (counterDestination s + off) (s.regs.get .rax)
        rip := s.rip + BitVec.ofNat 64 size } := by
  rw [step_mov_mem_reg _ _ _ live rfl]
  have base : off + (s.regs.get .rsp + s.regs.get .rcx) = s.regs.get .rsp + s.regs.get .rcx + off := BitVec.add_comm ..
  simp [counterDestination, Cpu.getReg, Cpu.writeMem, Ea.addr, Ea.offset, Scale.toVal, BitVec.add_assoc,
    ← base]

private theorem counter_stage_frame (s : Cpu) (r : GPR) (off : Val) (size : Nat) (live : s.ms = none) :
    let out := execute (counterStage r off size) s
    out.ms = none ∧ counterDestination out = counterDestination s := by
  simp only [counterStage, execute, List.foldl_cons, List.foldl_nil]
  rw [move_effect _ _ _ live, reverse_effect _ _ (by exact live), store_word _ _ _ (by exact live)]
  simp (config := {decide := true}) only [live, counterDestination, Regs.get_set_ne, if_false, and_self]

private theorem counter_stage_data (a : Authority) (s : Cpu) (r : GPR) (off : Val) (size : Nat) (live : s.ms = none)
    (writable : DataPermitted a ⟨true, counterDestination s + off, 8⟩) : DataGrants a (counterStage r off size) s := by
  have permission (arg : DataAccess) (found : arg ∈ [⟨true, counterDestination s + off, 8⟩]) :
      DataPermitted a arg := by rw [List.mem_singleton.mp found]; exact writable
  refine ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨_, ?_, permission⟩, True.intro⟩
  rw [move_effect _ _ _ live, reverse_effect _ _ (by exact live)]
  simp (config := {decide := true}) [ctrAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Scale.toVal, counterDestination, Regs.get_set_ne,
    BitVec.add_assoc, BitVec.add_comm]

theorem store_counter_data (a : Authority) (s : Cpu) (live : s.ms = none)
    (writable : ∀ i : Fin 2, DataPermitted a ⟨true, counterDestination s + BitVec.ofNat 64 (8 * i.val), 8⟩) :
    DataGrants a storeCounterCode s := by
  unfold storeCounterCode
  rw [data_grants_append]
  obtain ⟨running, pointer⟩ := counter_stage_frame s .r14 0 4 live
  refine ⟨counter_stage_data a s .r14 0 4 live (writable 0), counter_stage_data a _ .r15 8 5 running ?_⟩
  rw [pointer]
  exact writable 1

theorem store_counter_effect (s : Cpu) (live : s.ms = none) :
    let out := execute storeCounterCode s
    out.mem = (s.mem.writeSize .q (counterDestination s) (Arm64.rev64 (s.regs.get .r14))).writeSize .q
      (counterDestination s + 8#64) (Arm64.rev64 (s.regs.get .r15)) ∧ counterRegisters out = counterRegisters s ∧
      out.rip = s.rip + 21#64 ∧ out.ms = none ∧ out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get .rcx = s.regs.get .rcx ∧
      (∀ r, r ≠ .rax → out.regs.get r = s.regs.get r) := by
  simp only [storeCounterCode, counterStage, execute, List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil]
  simp (config := {decide := true}) only [store_word, move_effect, reverse_effect, live, counterDestination,
    counterRegisters, Regs.get_set_same, Regs.get_set_ne, reduceCtorEq, not_false_eq_true, BitVec.add_assoc,
    BitVec.reduceAdd, BitVec.add_zero, BitVec.ofNat_eq_ofNat, true_and, and_self]
  intro r other
  rw [Regs.get_set_ne _ _ _ _ (Ne.symm other), Regs.get_set_ne _ _ _ _ (Ne.symm other),
    Regs.get_set_ne _ _ _ _ (Ne.symm other), Regs.get_set_ne _ _ _ _ (Ne.symm other)]

theorem load_counter_data (a : Authority) (s : Cpu) (live : s.ms = none)
    (low : DataPermitted a ⟨false, s.regs.get .rsi, 8⟩) (high : DataPermitted a ⟨false, s.regs.get .rsi + 8#64, 8⟩) :
    DataGrants a loadCounterCode s := by
  refine ⟨⟨[⟨false, s.regs.get .rsi, 8⟩], ?_, ?_⟩, ⟨[], rfl, by simp⟩,
    ⟨[⟨false, s.regs.get .rsi + 8#64, 8⟩], ?_, ?_⟩, ⟨[], rfl, by simp⟩, True.intro⟩
  · simp [ctrAccesses, counterLoad, loadWord, Crypto.ChaCha20.X86_64.fromReg, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset]
  · intro e hit
    obtain rfl := List.mem_singleton.mp hit
    exact low
  · change ctrAccesses (step (counterReverse .r14) (step (counterLoad .r14 0 3) s)) (counterLoad .r15 8 4) = _
    rw [counterLoad, load_word_effect _ _ _ _ _ live, reverse_effect _ _ (by exact live)]
    simp (config := {decide := true}) [ctrAccesses, counterLoad, loadWord, Crypto.ChaCha20.X86_64.fromReg,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      Ea.addr, Ea.offset, Regs.get_set_ne, BitVec.add_comm]
  · intro e hit
    obtain rfl := List.mem_singleton.mp hit
    exact high

end Crypto.AES128CTR.X86_64
