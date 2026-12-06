import Proofs.KzgCellChallenge.X86Control

namespace Crypto.Kzg.CellChallenge.X86_64

open X86

def indexWord (cell : Bool) (s : Cpu) : Val :=
  Arm64.rev64 (indexedValue s (if cell then 32#64 else 24#64))

def indexState (cell : Bool) (s : Cpu) : Cpu :=
  {s with
    regs := (s.regs.set .rsi (tableAddress s (if cell then 32#64 else 24#64))).set .rax (indexWord cell s)
    mem := s.mem.writeSize .q (s.regs.get .rdi + (if cell then 8#64 else 0#64)) (indexWord cell s)
    rip := s.rip + (if cell then 15#64 else 14#64)}

set_option maxRecDepth 8192 in
theorem index_effect (cell : Bool) (s : Cpu) (live : s.ms = none) :
    run (writeIndex cell) s = indexState cell s := by
  cases cell <;> simp only [writeIndex, Bool.false_eq_true, if_false, if_true,
    run, List.foldl_cons, List.foldl_nil]
  all_goals
    rw [load_effect _ _ _ _ _ live, table_load _ _ (by exact live),
      bswap_step _ (by exact live), store_effect _ _ _ _ _ (by exact live)]
    simp (config := {decide := true}) [indexState, indexWord, indexedValue, tableEntry, tableAddress,
      Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc]

end Crypto.Kzg.CellChallenge.X86_64
