import Proofs.Keccak256.ARM64Absorb
import Proofs.Keccak256.ARM64Return

namespace Crypto.Keccak256.ARM64

open Crypto.ARM64.Imported
open EthLib.Cryptography.Hash.Keccak
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

private theorem run_append (a b : List Arm64.Instr) (cpu : Arm64.State) :
    runRoundCode (a ++ b) cpu = runRoundCode b (runRoundCode a cpu) := by
  simp only [runRoundCode, List.foldl_append]

private theorem single (i : Arm64.Instr) (cpu : Arm64.State) :
    runRoundCode [i] cpu = Arm64.execInstWithSvc Arm64.noSyscalls i cpu := rfl

private theorem absorb_index_zero (cpu : Arm64.State) :
    Arm64.execInstWithSvc Arm64.noSyscalls absorbSetup cpu = (cpu.writeReg64 .x9 0#64).advancePC := by
  simp [absorbSetup, Arm64.execInstWithSvc, Arm64.execMoveWide, Arm64.State.writeReg]

def blockCode (roundBody : List Arm64.Instr) : List Arm64.Instr :=
  [absorbSetup] ++ absorbPrefix 17 ++ preparePermutation ++ permutationCode roundBody 24 ++ [afterBlock]

structure BlockEntry (base : Address) (cpu : Arm64.State) (block : Nat → UInt64) : Prop where
  pc : cpu.pc = base + 0xb8#64
  access : RoundAccess cpu
  blockRead : ∀ i < 17, cpu.mem.canRead (wordAddress (cpu.readReg64 .x2) i) 8 = true
  blockWords : ∀ i < 17, cpu.mem.read64 (wordAddress (cpu.readReg64 .x2) i) = (block i).toBitVec
  separated : ∀ i < 17, ∀ k : Fin 8,
    136 ≤ (wordAddress (cpu.readReg64 .x2) i + BitVec.ofNat 64 k.val - cpu.sp).toNat
  tableRead : ∀ i : Fin ROUNDS, cpu.mem.canRead (wordAddress (base + 0x5c0#64) i.val) 8 = true
  tableWords : ∀ i : Fin ROUNDS, cpu.mem.read64 (wordAddress (base + 0x5c0#64) i.val) = RC[i].toBitVec
  tableOutside : ∀ i : Fin ROUNDS, ∀ k : Fin 8, OutsideFrameWords cpu.sp
    (wordAddress (base + 0x5c0#64) i.val + BitVec.ofNat 64 k.val)

structure BlockExit (base : Address) (cpu out : Arm64.State) (block : Nat → UInt64) : Prop where
  pc : out.pc = base + (if cpu.readReg64 .x4 = 0#64 then 0x48 else 0x5a0)
  stack : out.sp = cpu.sp
  status : out.status = cpu.status
  data : out.readReg64 .x2 = cpu.readReg64 .x2 + 136#64
  count : out.readReg64 .x3 = cpu.readReg64 .x3 - 136#64
  last : out.readReg64 .x4 = cpu.readReg64 .x4
  output : out.readReg64 .x1 = cpu.readReg64 .x1
  link : out.readReg64 .lr = cpu.readReg64 .lr
  access : RoundAccess out
  state : lanes out = keccakF (Internal.absorbBlock RATE_256 (lanes cpu) (fun off => block (off / 8)) 0)
  external : ∀ p, OutsideFrameWords cpu.sp p → out.mem.cells p = cpu.mem.cells p

theorem afterRegion {frame p : Address} (external : OutsideFrameWords frame p) :
    400 ≤ (p - frame).toNat := by
  by_contra! within
  let k := (p - frame).toNat
  let slot := k / 8
  let i : Fin 8 := ⟨k % 8, by omega⟩
  have matchByte : p = wordAddress frame slot + BitVec.ofNat 64 i.val := by
    rw [wordAddress_byte, show 8 * slot + i.val = k by dsimp [slot, i]; omega]
    exact (address_reconstruct _ _).symm
  exact external slot (by change k / 8 < 50; have : k < 400 := within; omega) i matchByte

theorem RoundAccess.rebase {cpu out : Arm64.State} (access : RoundAccess cpu)
    (stack : out.sp = cpu.sp) (memory : out.mem = cpu.mem) : RoundAccess out := by
  exact ⟨by simpa only [Arm64.State.spAligned, stack] using access.aligned,
    fun i hi => by rw [stack, memory]; exact access.readable i hi,
    fun i hi => by rw [stack, memory]; exact access.writable i hi⟩

private theorem setPc_view (cpu : Arm64.State) (newPc : Address) :
    lanes (cpu.setPC newPc) = lanes cpu := by
  unfold lanes
  congr 1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem block_fragments :
    checkFragment 0xb8 [absorbSetup] = true ∧
    checkFragment 0xd8 preparePermutation = true ∧ checkFragment 0x59c [afterBlock] = true := by
  decide +kernel

attribute [local irreducible] runRoundCode

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3800000 in
theorem run_block {base : Address} {code : List Arm64.Instr} (identified : roundCode = some code)
    (cpu : Arm64.State) (block : Nat → UInt64) (entry : BlockEntry base cpu block)
    (running : cpu.status = .Running) :
    BlockExit base cpu (runRoundCode (blockCode code) cpu) block ∧ AddressPath base cpu (blockCode code) := by
  let initial := (cpu.writeReg64 .x9 0#64).advancePC
  have pointer : initial.readReg64 .x2 = cpu.readReg64 .x2 := by
    simp (config := { decide := true }) [initial, Arm64.Reg.x2, Arm64.Reg.x9]
  have start : CycleEntry base initial 0 := by
    refine ⟨?_, ?_, ?_⟩
    · change cpu.pc + 4#64 = _
      rw [entry.pc, BitVec.add_assoc]
      rfl
    · simp [initial, Arm64.Reg.x9]
    · exact entry.access.rebase rfl rfl
  have fullRead (i : Nat) (inside : i < 17) : initial.mem.canRead (wordAddress (initial.readReg64 .x2) i) 8 = true := by
    rw [pointer]
    exact entry.blockRead i inside
  have distinct (i : Nat) (inside : i < 17) (k : Fin 8) :
      136 ≤ (wordAddress (initial.readReg64 .x2) i + BitVec.ofNat 64 k.val - initial.sp).toNat := by
    rw [pointer]
    exact entry.separated i inside k
  have initialRunning : initial.status = .Running := running
  have absorbed := absorb_prefix base initial start fullRead distinct 17 (by decide) initialRunning
  let mixed := runRoundCode (absorbPrefix 17) initial
  let prepared := runRoundCode preparePermutation mixed
  have prepare := prepare_effect mixed
  have frame : prepared.sp = cpu.sp := by
    rw [show prepared = _ from prepare]
    exact absorbed.stack
  have heldMem : prepared.mem = mixed.mem := by
    rw [show prepared = _ from prepare]
    rfl
  have sample (i : Fin ROUNDS) (k : Fin 8) :
      prepared.mem.cells (wordAddress (base + 0x5c0#64) i.val + BitVec.ofNat 64 k.val) =
        cpu.mem.cells (wordAddress (base + 0x5c0#64) i.val + BitVec.ofNat 64 k.val) := by
    rw [heldMem]
    exact absorbed.outside _ (Nat.le_trans (by decide) (afterRegion (entry.tableOutside i k)))
  have starting : PermutationEntry base (base + 0x5c0#64) prepared 0 24 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show prepared = _ from prepare]
      change mixed.pc + 16#64 = base + 0xe8#64
      rw [absorbed.next.pc, BitVec.add_assoc]
      rfl
    · rw [show prepared = _ from prepare]
      simp (config := { decide := true }) [Arm64.State.setPC, Arm64.State.readReg64, Arm64.RegFile.read, Arm64.State.writeReg64, Arm64.RegFile.write,
        Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x5, Arm64.Reg.x6, wordAddress]
      rw [show mixed.pc = base + 0xd8#64 from absorbed.next.pc, BitVec.add_assoc]
      rfl
    · rw [show prepared = _ from prepare]
      simp (config := { decide := true }) [Arm64.State.setPC, Arm64.State.readReg64, Arm64.RegFile.read, Arm64.State.writeReg64, Arm64.RegFile.write,
        Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x5, Arm64.Reg.x6]
    · exact absorbed.next.access.rebase (frame.trans absorbed.stack.symm) heldMem
    · intro i
      rw [canRead_cells_eq prepared.mem cpu.mem _ _ (fun k bounded => sample i ⟨k, bounded⟩)]
      exact entry.tableRead i
    · intro i
      rw [read64_eq_of_cells _ (sample i)]
      exact entry.tableWords i
    · rw [frame]
      exact entry.tableOutside
  have prepRunning : prepared.status = .Running := by
    rw [show prepared = _ from prepare]
    exact absorbed.status.trans initialRunning
  obtain ⟨permutation, ready, stack, status, memory, regs, roundsPath⟩ :=
    run_permutation identified 24 0 prepared (by decide) starting prepRunning
  let permuted := runRoundCode (permutationCode code 24) prepared
  have lastBefore : prepared.readReg64 .x4 = cpu.readReg64 .x4 := by
    rw [show prepared = _ from prepare]
    have original : mixed.readReg64 .x4 = initial.readReg64 .x4 := absorbed.regs 4 (by decide)
    simp (config := { decide := true }) [Arm64.State.setPC, Arm64.State.readReg64, Arm64.RegFile.read, Arm64.State.writeReg64, Arm64.RegFile.write,
      Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6]
    exact original.trans (by simp (config := { decide := true }) [initial, Arm64.State.advancePC, Arm64.State.writeReg64, Arm64.RegFile.write, Arm64.State.readReg64, Arm64.RegFile.read, Arm64.Reg.x4, Arm64.Reg.x9])
  have last : permuted.readReg64 .x4 = cpu.readReg64 .x4 := (regs 4 (by decide)).trans lastBefore
  have returned := afterBlock_effect permuted base ready.pc
  have state : lanes prepared = Internal.absorbBlock RATE_256 (lanes cpu) (fun off => block (off / 8)) 0 := by
    have input (i : Nat) (inside : i < 17) : initial.mem.read64 (wordAddress (initial.readReg64 .x2) i) = (block i).toBitVec := by
      rw [pointer]
      exact entry.blockWords i inside
    have same : lanes mixed = lanes prepared := by
      unfold lanes
      rw [show (fun lane => readWord mixed.sp mixed (.stack lane)) =
        (fun lane => readWord prepared.sp prepared (.stack lane)) from by
          funext lane
          simp only [readWord, frame, heldMem, show mixed.sp = cpu.sp from absorbed.stack]]
    rw [← same, absorb_state _ _ _ absorbed block input]
    rfl
  have initPath : AddressPath base cpu [absorbSetup] := fragment_path
    (checked_fragment block_fragments.1) entry.pc (by rw [single, absorb_index_zero]; exact initialRunning)
  have preparePath : AddressPath base mixed preparePermutation := fragment_path
    (checked_fragment block_fragments.2.1) absorbed.next.pc prepRunning
  have exitPath : AddressPath base permuted [afterBlock] := fragment_path
    (checked_fragment block_fragments.2.2) ready.pc (by
      rw [single, returned]
      exact status.trans prepRunning)
  have path : AddressPath base cpu (blockCode code) := by
    unfold blockCode
    refine (((initPath.append ?_).append ?_).append ?_).append ?_
    · rw [single, absorb_index_zero]; exact absorbed.path
    · simp only [run_append, single, absorb_index_zero]; exact preparePath
    · simp only [run_append, single, absorb_index_zero]; exact roundsPath
    · simp only [run_append, single, absorb_index_zero]; exact exitPath
  refine ⟨?_, path⟩
  simp only [blockCode, run_append, single, absorb_index_zero]
  change BlockExit base cpu (Arm64.execInstWithSvc Arm64.noSyscalls afterBlock permuted) block
  rw [returned, last]
  refine ⟨rfl, stack.trans frame, ?_, ?_, ?_, last, ?_, ?_, ready.access.rebase rfl rfl, ?_, ?_⟩
  · have before : prepared.status = cpu.status := by
      rw [show prepared = _ from prepare]
      exact absorbed.status
    exact status.trans before
  · have retained : permuted.readReg64 .x2 = prepared.readReg64 .x2 := regs 2 (by decide)
    rw [show (permuted.setPC _).readReg64 .x2 = permuted.readReg64 .x2 by cases permuted; rfl, retained,
      show prepared = _ from prepare]
    have original : mixed.readReg64 .x2 = initial.readReg64 .x2 := absorbed.regs 2 (by decide)
    simp (config := { decide := true }) [Arm64.State.setPC, Arm64.State.readReg64, Arm64.RegFile.read, Arm64.State.writeReg64, Arm64.RegFile.write,
      Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x5, Arm64.Reg.x6]
    have before := original.trans pointer
    simpa [Arm64.State.readReg64, Arm64.RegFile.read, Arm64.Reg.x2] using before
  · have retained : permuted.readReg64 .x3 = prepared.readReg64 .x3 := regs 3 (by decide)
    rw [show (permuted.setPC _).readReg64 .x3 = permuted.readReg64 .x3 by cases permuted; rfl, retained,
      show prepared = _ from prepare]
    have original : mixed.readReg64 .x3 = initial.readReg64 .x3 := absorbed.regs 3 (by decide)
    simp (config := { decide := true }) [Arm64.State.setPC, Arm64.State.readReg64, Arm64.RegFile.read, Arm64.State.writeReg64, Arm64.RegFile.write,
      Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x5, Arm64.Reg.x6]
    have before : initial.readReg64 .x3 = cpu.readReg64 .x3 := by
      simp (config := { decide := true }) [initial, Arm64.State.advancePC, Arm64.State.writeReg64,
        Arm64.RegFile.write, Arm64.State.readReg64, Arm64.RegFile.read, Arm64.Reg.x3, Arm64.Reg.x9]
    simpa [Arm64.State.readReg64, Arm64.RegFile.read, Arm64.Reg.x3] using original.trans before
  · change permuted.readReg64 .x1 = cpu.readReg64 .x1
    rw [regs 1 (by decide), show prepared = _ from prepare]
    simpa (config := { decide := true }) [Arm64.State.setPC, Arm64.State.readReg64, Arm64.RegFile.read,
      Arm64.State.writeReg64, Arm64.RegFile.write, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3,
      Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x9, Arm64.State.advancePC, initial] using absorbed.regs 1 (by decide)
  · change permuted.readReg64 .lr = cpu.readReg64 .lr
    rw [regs 30 (by decide), show prepared = _ from prepare]
    simpa (config := { decide := true }) [Arm64.State.setPC, Arm64.State.readReg64, Arm64.RegFile.read,
      Arm64.State.writeReg64, Arm64.RegFile.write, Arm64.Reg.lr, Arm64.Reg.x2, Arm64.Reg.x3,
      Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x9, Arm64.State.advancePC, initial] using absorbed.regs 30 (by decide)
  · rw [setPc_view, permutation, roundLoop_eq, state]
  · intro p outside
    have untouched := memory p (by rwa [frame])
    rw [heldMem] at untouched
    exact untouched.trans (absorbed.outside p (Nat.le_trans (by decide) (afterRegion outside)))

end Crypto.Keccak256.ARM64
