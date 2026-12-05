import Proofs.KzgRootsOfUnity.RISCVResources
import Proofs.KzgRootsOfUnity.RISCVRegisterFrame
import Proofs.KzgRootsOfUnity.RISCVPreludeEvents

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access pc_advance pc_write)
open Crypto.Kzg.FrPow (ExponentWords limbAt)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open Crypto.P256.ModAdd.RISCV64 (writeLimbs wordAt)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.Kzg.FrInverse.RISCV64 (framed)

def preparationEvents (base sp : Addr) (k : Nat) :=
  (((((entryEvents base sp ++ logEvents base k) ++ exponentHeadEvents base) ++ exponentReads base) ++
      exponentShiftEvents base) ++ exponentWrites base (sp - 176#64)) ++ generatorCallEvents base

structure Prepared (base : Addr) (s out : CPU) (order : Nat) : Prop where
  path : ∃ events : List (List Access), events.length ≤ 200 ∧ LinkedReplay base s events out ∧
    events = preparationEvents base (s.reg 2#5) (Nat.log2 order)
  pc : out.pc = fromU64Base base
  link : out.reg 1#5 = base + 0x88#64
  stack : out.reg 2#5 = locals s
  dest : out.reg 10#5 = locals s + 32#64
  seven : out.reg 11#5 = 7#64
  output : out.reg 9#5 = s.reg 10#5
  orderReg : out.reg 18#5 = BitVec.ofNat 64 order
  exponentWords : ∀ i : Fin 4, out.mem.read64 (locals s + BitVec.ofNat 64 (8 * i.val)) =
    (ExponentWords.ofNat (exponent order)).word i.val
  memory : ∃ words, out.mem = writeLimbs (framed 64 s).mem (locals s) words

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem prepare_exponent {base : Addr} {s : CPU} {k : Nat} (c : Invocation base s (2 ^ k))
    (lower : 1 ≤ k) (upper : k ≤ 32) : ∃ out, Prepared base s out (2 ^ k) := by
  have start := enter_log c
  obtain ⟨counted, _, logCount, loopPath, count, logTrace⟩ := log_loop (logStart s) k 0 (by omega)
    start.scan start.counter start.pc (start.path.keeps_code c.code) (start.path.keep_fetch c.root_fetch)
  have front := start.path.append loopPath
  have countedPc : counted.pc = base + 0x30#64 := by rw [count.pc, start.pc, BitVec.add_assoc]; rfl
  have countedStack : counted.reg 2#5 = locals s := (count.kept _ (by decide) (by decide)).trans start.frame
  have countedReg (r : Reg) (a : r ≠ 5#5) (b : r ≠ 6#5) :
      counted.reg r = (logStart s).reg r := count.kept r a b
  let loadHead := exponentLoads.take 4
  let loadTail := exponentLoads.drop 4
  let beforeLoads := runCode loadHead counted
  have index : counted.reg 5#5 = BitVec.ofNat 64 k := by simpa only [Nat.zero_add] using count.index
  have ⟨source, complement, index', loadPc, headMem⟩ := exponent_address countedPc k upper index
  have headData : DataGrants loadHead counted := ⟨rfl, rfl, rfl, rfl, trivial⟩
  have headPath := fragment_replay exponent_fragments.1 countedPc (front.keeps_code c.code)
    (front.keep_fetch c.root_fetch) headData
  have first := front.append headPath
  have pool : exponentPool base ∈ constants base := by simp [constants]
  have reads (i : Fin 4) : (Access.read (beforeLoads.reg 7#5 + BitVec.ofNat 64 (8 * i.val)) .double).permitted
      beforeLoads.mem = true := by
    have pos : beforeLoads.reg 7#5 = exponentAddress base := source
    rw [pos]
    have granted := c.pool_read_word first pool (8 * i.val) (by change 8 * i.val + 8 ≤ 32; have := i.isLt; omega)
    have align := add_aligned_8 (exponent_base_aligned c) (b := BitVec.ofNat 64 (8 * i.val)) (by
      rw [BitVec.toNat_ofNat]
      omega)
    simp only [Access.permitted, Crypto.RISCV64.Width.bytes, align, beq_self_eq_true, Bool.true_and]
    exact granted
  have loadedPath := fragment_replay exponent_fragments.2.1 loadPc (first.keeps_code c.code)
    (first.keep_fetch c.root_fetch) (exponent_load_grants beforeLoads reads)
  let loaded := runCode loadTail beforeLoads
  have ⟨w0, w1, w2, w3, n, n', loadMem, pcAfterLoad⟩ := literal_words beforeLoads
  have loadedPc : loaded.pc = base + 0x50#64 := by rw [pcAfterLoad, loadPc, BitVec.add_assoc]; rfl
  let shifted := runCode exponentShift loaded
  have pure : DataGrants exponentShift loaded :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
  have throughLoad := first.append loadedPath
  have shiftPath := fragment_replay exponent_fragments.2.2.1 loadedPc (throughLoad.keeps_code c.code)
    (throughLoad.keep_fetch c.root_fetch) pure
  have throughShift := throughLoad.append shiftPath
  have limb (i : Fin 4) : beforeLoads.mem.read64 (exponentAddress base + BitVec.ofNat 64 (8 * i.val)) =
      Crypto.Kzg.FrPow.limb modulusMinusOne i.val :=
    (c.pool_word first pool _ (by change 8 * i.val + 8 ≤ 32; have := i.isLt; omega)).trans (c.exponentBytes i)
  have sourceEq : beforeLoads.reg 7 = exponentAddress base := source
  have beforeShiftCount : loaded.reg 5 = BitVec.ofNat 64 k := n.trans (index'.trans index)
  have beforeShiftComplement : loaded.reg 6 = BitVec.ofNat 64 (64 - k) := n'.trans complement
  have ⟨_, _, _, _, shiftPc, shiftMem⟩ := exponent_shift_words loaded k lower upper beforeShiftCount beforeShiftComplement
  have shiftedPc : shifted.pc = base + 0x78#64 := by
    rw [shiftPc, loadedPc, BitVec.add_assoc]
    rfl
  have kept (r : Reg)
      (main : (loadHead ++ loadTail ++ exponentShift).all (fun op => !(op.registerTarget == some r)) = true) :
      shifted.reg r = counted.reg r := by
    have keep := kept_register _ counted r main
    simpa only [run_append] using keep
  have shiftStack := (kept 2#5 (by decide +kernel)).trans countedStack
  have shiftWord (i : Fin 4) :
      limbAt (shiftedWords shifted) i.val = (ExponentWords.ofNat (exponent (2 ^ k))).word i.val := by
    apply exponent_limbs loaded k lower upper beforeShiftCount beforeShiftComplement _ _ _ _ i.val i.isLt
    · rw [w0, sourceEq]
      simpa using limb 0
    · rw [w1, sourceEq]; exact limb 1
    · rw [w2, sourceEq]; exact limb 2
    · rw [w3, sourceEq]; exact limb 3
  have stackBase : (stackArea s).base + 256#64 = locals s := congrArg Crypto.Baseline.Region.base (exponent_slice s).symm
  have writes (i : Fin 4) : (Access.write (shifted.reg 2#5 + BitVec.ofNat 64 (8 * i.val)) .double).permitted shifted.mem = true := by
    rw [shiftStack]
    have grant := c.stack_write_word throughShift (256 + 8 * i.val)
      (by change 256 + 8 * i.val + 8 ≤ 432; have := i.isLt; omega)
    have align : (locals s + BitVec.ofNat 64 (8 * i.val)).toNat % 8 = 0 := by
      apply add_aligned_8
      · have := locals_aligned c
        omega
      · rw [BitVec.toNat_ofNat]
        omega
    simp only [Access.permitted, Crypto.RISCV64.Width.bytes, align, beq_self_eq_true, Bool.true_and]
    rw [← stackBase, BitVec.add_assoc]
    change shifted.mem.canWrite ((stackArea s).base +
      (BitVec.ofNat 64 256 + BitVec.ofNat 64 (8 * i.val))) 8 = true
    rw [← BitVec.ofNat_add]
    exact grant
  let stored := runCode exponentStores shifted
  have storedPc : stored.pc = base + 0x80#64 := by
    dsimp only [stored]
    rw [store_exponent, pc_advance, pc_write, shiftedPc, BitVec.add_assoc]
    rfl
  have storedStack : stored.reg 2#5 = locals s := by
    dsimp only [stored]
    rw [store_exponent, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_write]
    exact shiftStack
  have storePath := fragment_replay exponent_fragments.2.2.2.1 shiftedPc (throughShift.keeps_code c.code)
    (throughShift.keep_fetch c.root_fetch) (exponent_store_grants shifted writes)
  have throughStore := throughShift.append storePath
  let callCode := prepareGenerator ++ [nearCall riscvFromU64Delta riscvFromU64Call]
  let child := runCode callCode stored
  have callPath := fragment_replay exponent_fragments.2.2.2.2 storedPc (throughStore.keeps_code c.code)
    (throughStore.keep_fetch c.root_fetch) (by exact ⟨rfl, rfl, rfl, trivial⟩)
  have args := call_generator_effect storedPc
  have saveReg (r : Reg) (h : (exponentStores ++ callCode).all (fun op => !(op.registerTarget == some r)) = true) :
      child.reg r = shifted.reg r := by
    simpa only [run_append] using kept_register _ shifted r h
  refine ⟨child, ⟨_, ?_, throughStore.append callPath, ?_⟩, args.pc, args.link,
    args.stack.trans storedStack, args.destination.trans (congrArg (· + 32#64) storedStack), args.input,
    ?_, ?_, ?_, ?_⟩
  · simp only [List.length_append, observations_length, logCount]
    have static : (enter ++ logInit).length + (exponentLoads.take 4).length +
        (exponentLoads.drop 4).length + exponentShift.length + exponentStores.length + callCode.length ≤ 70 := by
      decide +kernel
    simp only [callCode, List.length_append] at static
    omega
  · have init := entry_events s
    rw [c.pc] at init
    simp only [preparationEvents, Nat.log2_two_pow]
    rw [init, logTrace, exponent_head_events countedPc, exponent_read_events loadPc source,
      shift_events loadedPc, exponent_write_events shiftedPc shiftStack, generator_call_events storedPc]
    rfl
  · exact (saveReg 9#5 (by decide +kernel)).trans ((kept 9#5 (by decide +kernel)).trans
      ((countedReg 9#5 (by decide) (by decide)).trans start.table))
  · exact (saveReg 18#5 (by decide +kernel)).trans ((kept 18#5 (by decide +kernel)).trans
      ((countedReg 18#5 (by decide) (by decide)).trans start.orderReg))
  · intro i
    rw [args.memory, ← shiftStack]
    exact (stored_exponent_word shifted i).trans (shiftWord i)
  · have firstMem : (logStart s).mem = (framed 64 s).mem := by
      rw [entered_log_effect]
      rfl
    have content : shifted.mem = (framed 64 s).mem :=
      shiftMem.trans (loadMem.trans (headMem.trans (count.memory.trans firstMem)))
    have afterStore : stored.mem = writeLimbs shifted.mem (shifted.reg 2#5) (shiftedWords shifted) := by
      dsimp only [stored]
      rw [store_exponent, Crypto.RISCV64.memory_advance, Crypto.RISCV64.memory_write]
      rfl
    exact ⟨shiftedWords shifted, (args.memory.trans afterStore).trans
      (congrArg₂ (fun m p => writeLimbs m p (shiftedWords shifted)) content shiftStack)⟩

end Crypto.Kzg.RootsOfUnity.RISCV64
