import Proofs.AES128GHASH.X86.BoundaryPaths

namespace AES128GHASH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (CodeAuthority loadWord load_word_effect move move_effect)

private def loadPair (r ptr : GPR) (off : Val) (len : Nat) : List Instr :=
  [loadWord r ptr off len, swapReg r]

private theorem load_pair_trace (s : Cpu) (r ptr : GPR) (off : Val) (len : Nat) :
    dataTrace (loadPair r ptr off len) s = [⟨false, s.regs.get ptr + off, 8⟩] := by
  change [(⟨false, (fromReg ptr off).addr s (s.rip + BitVec.ofNat 64 len), 8⟩ : DataAccess)] = _
  simp [fromReg, Ea.addr, Ea.offset, BitVec.add_comm]

private theorem load_pair_keeps (s : Cpu) (r ptr : GPR) (off : Val) (len : Nat) (live : s.ms = none)
    (kept : GPR) (other : kept ≠ r) :
    (execute (loadPair r ptr off len) s).regs.get kept = s.regs.get kept ∧
    (execute (loadPair r ptr off len) s).ms = none := by
  simp only [loadPair, execute, List.foldl_cons, List.foldl_nil]
  rw [load_word_effect _ _ _ _ _ live, swap_word _ _ (by exact live)]
  exact ⟨by rw [Regs.get_set_ne _ _ _ _ other.symm, Regs.get_set_ne _ _ _ _ other.symm], live⟩

attribute [local irreducible] execute

set_option maxRecDepth 8192 in
theorem load_state_trace (s : Cpu) (live : s.ms = none) :
    dataTrace loadState s =
      [⟨false, s.regs.get .rdi, 8⟩, ⟨false, s.regs.get .rdi + 8#64, 8⟩,
       ⟨false, s.regs.get .rsi, 8⟩, ⟨false, s.regs.get .rsi + 8#64, 8⟩] := by
  let positions := execute [move .rbp .rdi] s
  let yHi := execute (loadPair .r8 .rdi 0 3) positions
  let yLo := execute (loadPair .r9 .rdi 8 4) yHi
  let hHi := execute (loadPair .r10 .rsi 0 3) yLo
  have shape : loadState = [move .rbp .rdi] ++ (loadPair .r8 .rdi 0 3 ++ (loadPair .r9 .rdi 8 4 ++
      (loadPair .r10 .rsi 0 3 ++ loadPair .r11 .rsi 8 4))) := rfl
  have moved : positions = {s with regs := s.regs.set .rbp (s.regs.get .rdi), rip := s.rip + 3#64} := by
    unfold positions
    simp only [execute, List.foldl_cons, List.foldl_nil, move_effect _ _ _ live]
  have liveMove : positions.ms = none := (congrArg Cpu.ms moved).trans live
  have yPtr : positions.regs.get .rdi = s.regs.get .rdi := by
    rw [moved]
    simp (config := {decide := true}) only [Regs.get_set_ne]
  have hPtr : positions.regs.get .rsi = s.regs.get .rsi := by
    rw [moved]
    simp (config := {decide := true}) only [Regs.get_set_ne]
  have yKeeps (r : GPR) (different : r ≠ .r8) : yHi.regs.get r = positions.regs.get r :=
    (load_pair_keeps positions .r8 .rdi 0 3 liveMove r different).1
  have liveHi : yHi.ms = none := (load_pair_keeps positions .r8 .rdi 0 3 liveMove .rsi (by decide)).2
  have yLower : yHi.regs.get .rdi = s.regs.get .rdi := (yKeeps .rdi (by decide)).trans yPtr
  have hUpper : yLo.regs.get .rsi = s.regs.get .rsi :=
    (load_pair_keeps yHi .r9 .rdi 8 4 liveHi .rsi (by decide)).1.trans ((yKeeps .rsi (by decide)).trans hPtr)
  have liveLo : yLo.ms = none := (load_pair_keeps yHi .r9 .rdi 8 4 liveHi .rsi (by decide)).2
  have hLower : hHi.regs.get .rsi = s.regs.get .rsi :=
    (load_pair_keeps yLo .r10 .rsi 0 3 liveLo .rsi (by decide)).1.trans hUpper
  have none : dataTrace [move .rbp .rdi] s = [] := rfl
  rw [shape, data_trace_append, none, List.nil_append, data_trace_append, data_trace_append, data_trace_append]
  simp only [load_pair_trace, List.cons_append, List.nil_append]
  change ([⟨false, positions.regs.get .rdi + 0#64, 8⟩, ⟨false, yHi.regs.get .rdi + 8#64, 8⟩,
    ⟨false, yLo.regs.get .rsi + 0#64, 8⟩, ⟨false, hHi.regs.get .rsi + 8#64, 8⟩] : List DataAccess) = _
  rw [yPtr, yLower, hUpper, hLower]
  rw [BitVec.add_zero, BitVec.add_zero]

theorem store_state_trace (s : Cpu) (live : s.ms = none) :
    dataTrace storeState s = [⟨true, s.regs.get .rbp, 8⟩, ⟨true, s.regs.get .rbp + 8#64, 8⟩] := by
  let reversedHi := X86.step (swapReg .r8) s
  let reversed := X86.step (swapReg .r9) reversedHi
  let first := X86.step ⟨.mov .q (.mem (fromReg .rbp 0#64)) (.reg .r8), 4⟩ reversed
  have active : reversedHi.ms = none := (congrArg Cpu.ms (swap_word s .r8 live)).trans live
  have active2 : reversed.ms = none := (congrArg Cpu.ms (swap_word reversedHi .r9 active)).trans active
  have ptr : reversed.regs.get .rbp = s.regs.get .rbp := by
    have prior : reversedHi.regs.get .rbp = s.regs.get .rbp := by
      change (X86.step (swapReg .r8) s).regs.get .rbp = _
      rw [swap_word _ .r8 live]
      simp (config := {decide := true}) only [Regs.get_set_ne]
    change (X86.step (swapReg .r9) reversedHi).regs.get .rbp = _
    rw [swap_word _ .r9 active]
    simpa (config := {decide := true}) only [Regs.get_set_ne] using prior
  have ptrFirst : first.regs.get .rbp = s.regs.get .rbp :=
    (congrArg (fun cpu : Cpu => cpu.regs.get .rbp) (store_word reversed .r8 0#64 active2)).trans ptr
  change [(⟨true, (fromReg .rbp 0#64).addr reversed (reversed.rip + 4#64), 8⟩ : DataAccess),
    ⟨true, (fromReg .rbp 8#64).addr first (first.rip + 4#64), 8⟩] = _
  simp [fromReg, Ea.addr, Ea.offset, ptr, ptrFirst, ← BitVec.add_comm]

private theorem load_checked : checkFragment 0xe loadState = true := by decide +kernel
private theorem store_checked : checkFragment 0xd8 storeState = true := by decide +kernel

theorem replay_load_state {base : Val} (call : Invocation base) :
    ∃ events, Replay base call.authority call.cpu (frameEnter ++ loadState) events (openCall call.cpu) := by
  let stack := execute frameEnter call.cpu
  obtain ⟨_, frame⟩ := replay_frame_enter call
  have established := frame_open call.cpu call.live
  have ready : stack.rip = base + 0xe#64 := by
    rw [show stack.rip = _ from established.2.1, call.entry]
  have rdi : stack.regs.get .rdi = call.cpu.regs.get .rdi := established.2.2.2.2.2 .rdi (by decide)
  have rsi : stack.regs.get .rsi = call.cpu.regs.get .rsi := established.2.2.2.2.2 .rsi (by decide)
  have allowed : DataGrants call.authority loadState stack := by
    apply data_grants_of_trace load_checked
    intro a seen
    rw [load_state_trace stack established.2.2.2.1, rdi, rsi] at seen
    let y := call.cpu.regs.get .rdi
    let h := call.cpu.regs.get .rsi
    have permitY : ReadWindow call.authority y 16 :=
      fun i within => call.stateRead _ (caller_region_contains_offset _ call.stateValid i within)
    have permitH : ReadWindow call.authority h 16 :=
      fun i within => call.keyRead _ (caller_region_contains_offset _ call.keyValid i within)
    have yHi : DataPermitted call.authority ⟨false, y + 0#64, 8⟩ := read_span (off := 0) (by decide) permitY
    have hHi : DataPermitted call.authority ⟨false, h + 0#64, 8⟩ := read_span (off := 0) (by decide) permitH
    rw [BitVec.add_zero] at yHi hHi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl | rfl | rfl
    · exact yHi
    · exact read_span (off := 8) (by decide) permitY
    · exact hHi
    · exact read_span (off := 8) (by decide) permitH
  have finalLive := (load_state_effect stack established.2.2.2.1).live
  obtain ⟨_, load⟩ := replay_fragment load_checked ready (frame.keeps_code call.code call.loaded)
    call.code allowed finalLive (established.2.2.2.2.1.trans call.direction)
  exact ⟨_, frame.append load⟩

theorem replay_store_state {base : Val} (call : Invocation base) (s : Cpu)
    (pc : s.rip = base + 0xd8#64) (image : loaded base s) (live : s.ms = none) (df : s.flags.df = false)
    (destination : s.regs.get .rbp = call.cpu.regs.get .rdi) :
    ∃ events, Replay base call.authority s storeState events (execute storeState s) := by
  have allowed : DataGrants call.authority storeState s := by
    apply data_grants_of_trace store_checked
    intro a seen
    rw [store_state_trace s live, destination] at seen
    let y := call.cpu.regs.get .rdi
    have permit : WriteWindow call.authority y 16 :=
      fun i within => call.stateWrite _ (caller_region_contains_offset _ call.stateValid i within)
    have high : DataPermitted call.authority ⟨true, y + 0#64, 8⟩ := write_span (off := 0) (by decide) permit
    rw [BitVec.add_zero] at high
    simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl
    · exact high
    · exact write_span (off := 8) (by decide) permit
  exact replay_fragment store_checked pc image call.code allowed (store_state_effect s live).live df

#print axioms replay_load_state
#print axioms replay_store_state
end AES128GHASH.X86_64
