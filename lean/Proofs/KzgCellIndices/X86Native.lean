import Proofs.KzgCellIndices.X86Loop
import Proofs.KzgCellIndices.Fragments
import Proofs.Poly1305.X86BlocksAccess

namespace Crypto.KzgCellIndices.X86_64

open X86 Crypto.Baseline
open Crypto.Reference.KzgCellIndices
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (Replay loaded CodeAuthority DataGrants checkFragment fragment_replay
  execute_append DataPermitted localAccesses)

private theorem branchData (s : Cpu) (a : Authority)
    (word : DataPermitted a ⟨false, s.regs.get .rdi, 8⟩) :
    DataGrants a [compareIndex, invalidJump] s := by
  refine ⟨⟨[⟨false, s.regs.get .rdi, 8⟩], ?_, ?_⟩, ⟨[], rfl, by simp⟩, trivial⟩
  · simp [compareIndex, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      Ea.addr, Ea.offset, Size.bytes]
  · intro access hit
    obtain rfl := List.mem_singleton.mp hit
    exact word

theorem emptyData (s : Cpu) (a : Authority) :
    DataGrants a [emptyTest, emptyJump] s := by
  exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

private theorem loopData (s : Cpu) (a : Authority) :
    DataGrants a [advanceInput, decrement, repeatJump] s := by
  exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

private theorem exitReplay {base : Val} (s : Cpu) (a : Authority) (status : Status)
    (pc : s.rip = base + (if status = .ok then 24 else 30))
    (loadedImage : loaded instructions base s) (codeRights : CodeAuthority instructions base a)
    (live : s.ms = none) (returnTarget : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (returnRead : DataPermitted a ⟨false, s.regs.get .rsp, 8⟩) :
    ∃ events, Replay instructions base a s (finish status) events (execute (finish status) s) := by
  have done := (finish_outcome s status live returnTarget).running
  have grants : DataGrants a (finish status) s := by
    cases status <;>
      refine ⟨⟨[], rfl, by simp⟩, ⟨[⟨false, s.regs.get .rsp, 8⟩], ?_, ?_⟩, trivial⟩ <;>
      try { intro access hit; obtain rfl := List.mem_singleton.mp hit; exact returnRead }
    all_goals
      simp [finish, returnCode, Status.number, step, Cpu.stopped, live, Cpu.setReg, Cpu.setRip,
        Cpu.readOperand, Cpu.writeOperand, Value.writeView, Value.trunc, wellFormed2, Operand.isMem,
        localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Regs.get_set_ne]
  cases status with
  | ok => exact fragment_replay fragments_checked.2.2.2.1 (by exact pc) loadedImage codeRights grants done
  | cellIndex => exact fragment_replay fragments_checked.2.2.2.2 (by exact pc) loadedImage codeRights grants done

attribute [local irreducible] execute

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem scan_replay {base : Val} (s : Cpu) (a : Authority) (n : Nat)
    (start : s.rip = base + (if n = 0 then 24 else 5))
    (fits : n < 2 ^ 64) (count : s.regs.get .rsi = BitVec.ofNat 64 n) (live : s.ms = none)
    (imageLoaded : loaded instructions base s) (codeRights : CodeAuthority instructions base a)
    (loopTarget : canonical (base + 5#64) = true) (errorTarget : canonical (base + 30#64) = true)
    (returnTarget : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (returnRead : DataPermitted a ⟨false, s.regs.get .rsp, 8⟩)
    (reads : ∀ j < n, DataPermitted a ⟨false, s.regs.get .rdi + BitVec.ofNat 64 (8 * j), 8⟩) :
    let indices := inputs (s.mem.readSize .q) (s.regs.get .rdi) n
    ∃ events, Replay instructions base a s (scanCode indices) events (execute (scanCode indices) s) := by
  induction n generalizing s with
  | zero => exact exitReplay s a .ok (by exact start) imageLoaded codeRights live returnTarget returnRead
  | succ n ih =>
      dsimp only
      rw [inputs_succ]
      let word := s.mem.readSize .q (s.regs.get .rdi)
      let index := encodeIndex word
      let indices := inputs (s.mem.readSize .q) (s.regs.get .rdi + 8) n
      let tested := execute [compareIndex, invalidJump] s
      change ∃ events, Replay instructions base a s (scanCode (index :: indices))
        events (execute (scanCode (index :: indices)) s)
      have atTest : s.rip = base + 5#64 := by simpa using start
      have testedState : tested = {s with
          flags := Flags.sub .q word 128#64 s.flags
          rip := s.rip + if word.toNat < 128 then 9 else 25} :=
        compare_and_branch s live (by rw [atTest, BitVec.add_assoc]; exact errorTarget)
      have testedLive : tested.ms = none := by rw [testedState]; exact live
      have testedImage : loaded instructions base tested := by rw [testedState]; exact imageLoaded
      have testedReturn : canonical (tested.mem.readSize .q (tested.regs.get .rsp)) = true := by
        rw [testedState]; exact returnTarget
      have testedSlot : DataPermitted a ⟨false, tested.regs.get .rsp, 8⟩ := by
        rw [testedState]; exact returnRead
      have firstRead : DataPermitted a ⟨false, s.regs.get .rdi, 8⟩ := by
        have atZero := reads 0 (by omega)
        change DataPermitted a ⟨false, s.regs.get .rdi + 0#64, 8⟩ at atZero
        simpa only [BitVec.add_zero] using atZero
      have checkTest : checkFragment instructions 5 [compareIndex, invalidJump] = true :=
        fragments_checked.2.1
      obtain ⟨_, first⟩ := fragment_replay checkTest (by exact atTest) imageLoaded codeRights
        (branchData s a firstRead) testedLive
      by_cases valid : indexValue index < cellsPerExtendedBlob
      · have condition : word.toNat < 128 := by simpa [index, cellsPerExtendedBlob] using valid
        have testedPC : tested.rip = base + 14#64 := by
          rw [testedState, atTest, if_pos condition, BitVec.add_assoc]
          rfl
        let next := execute [advanceInput, decrement, repeatJump] tested
        obtain ⟨nextPC, regs, mem, nextLive⟩ := advance_and_loop tested testedLive
          (by rw [testedPC, BitVec.add_assoc]; exact loopTarget)
        have checkedLoop : checkFragment instructions 14 [advanceInput, decrement, repeatJump] = true :=
          fragments_checked.2.2.1
        obtain ⟨_, advance⟩ := fragment_replay checkedLoop (by exact testedPC) testedImage codeRights
          (loopData tested a) nextLive
        have memory : next.mem = s.mem := by rw [mem, testedState]
        have stack : next.regs.get .rsp = s.regs.get .rsp := by
          rw [regs, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsi ≠ .rsp),
            Regs.get_set_ne _ _ _ _ (by decide : GPR.rdi ≠ .rsp), testedState]
        have pointer : next.regs.get .rdi = s.regs.get .rdi + 8#64 := by
          rw [regs, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsi ≠ .rdi), Regs.get_set_same, testedState]
        have dec : tested.regs.get .rsi - 1#64 = BitVec.ofNat 64 n := by
          rw [testedState, count]
          exact (count_successor n fits).1
        have nextCount : next.regs.get .rsi = BitVec.ofNat 64 n := by
          rw [regs, Regs.get_set_same, dec]
        have nextEntry : next.rip = base + (if n = 0 then 24 else 5) := by
          rw [nextPC, testedPC, dec]
          by_cases last : n = 0
          · simp [last, BitVec.add_assoc]
          · have nz : BitVec.ofNat 64 n ≠ 0#64 := mt (count_successor n fits).2.2.mp last
            simp [last, nz, BitVec.add_assoc]
        have nextImage : loaded instructions base next := by unfold loaded; rwa [memory]
        have nextReads : ∀ j < n, DataPermitted a ⟨false, next.regs.get .rdi + BitVec.ofNat 64 (8 * j), 8⟩ := by
          intro j less
          rw [pointer, BitVec.add_assoc]
          change DataPermitted a ⟨false, s.regs.get .rdi + (8#64 + BitVec.ofNat 64 (8 * j)), 8⟩
          rw [← BitVec.ofNat_add]
          simpa only [Nat.mul_add, Nat.mul_one, Nat.add_comm] using reads (j + 1) (by omega)
        have nextTarget : canonical (next.mem.readSize .q (next.regs.get .rsp)) = true := by
          rw [memory, stack]
          exact returnTarget
        have nextSlot : DataPermitted a ⟨false, next.regs.get .rsp, 8⟩ := by
          rw [stack]
          exact returnRead
        obtain ⟨_, replay⟩ := ih next nextEntry (by omega) nextCount nextLive nextImage
          nextTarget nextSlot nextReads
        have sameInputs : inputs (next.mem.readSize .q) (next.regs.get .rdi) n = indices := by rw [memory, pointer]; rfl
        simp only [sameInputs] at replay
        simp only [scanCode, if_pos valid, execute_append]
        exact ⟨_, first.append (advance.append replay)⟩
      · have condition : ¬word.toNat < 128 := by simpa [index, cellsPerExtendedBlob] using valid
        have testedPC : tested.rip = base + 30#64 := by
          rw [testedState, atTest, if_neg condition, BitVec.add_assoc]
          rfl
        obtain ⟨_, replay⟩ := exitReplay tested a .cellIndex testedPC testedImage codeRights
          testedLive testedReturn testedSlot
        simp only [scanCode, if_neg valid, execute_append]
        exact ⟨_, first.append replay⟩

end Crypto.KzgCellIndices.X86_64
