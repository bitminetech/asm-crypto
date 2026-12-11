import Proofs.SHA512Blocks.ARM64NativeShell
import Proofs.SHA512OneShot.ARM64BlockLoopFrame
import Reference.SHA512Blocks

namespace Crypto.SHA512Blocks.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved decoded_register_frame)
open Crypto.Reference.SHA512Block (Block State Word)
open Crypto.Reference.SHA512Blocks (compressBlocks)
open Crypto.SHA512Block.ARM64 (hashAddress inputHash digestWord)
open Crypto.SHA512OneShot.ARM64 (LoopInputs GateView blockGate blockGate_effect runBlocks
  runBlocks_frame runBlocks_hash runBlocks_keepsRegisters runBlocks_status)

def countValue (s : Arm64.State) : Word := s.mem.read64 (s.readReg64 .x2)
def prepared (s : Arm64.State) : Arm64.State := runDecoded nativeGate s
def computed (s : Arm64.State) (count : Nat) : Arm64.State := runBlocks count (prepared s)
def returned (s : Arm64.State) (count : Nat) : Arm64.State := runDecoded nativeReturn (computed s count)

structure PreparedView (s out : Arm64.State) : Prop where
  memory : out.mem = s.mem
  stack : out.sp = s.sp - 640#64
  count : out.readReg64 .x2 = countValue s
  source : out.readReg64 .x1 = s.readReg64 .x1
  hash : hashAddress out = hashAddress s
  cursor : out.pc = s.pc + (if countValue s = 0#64 then 920#64 else 12#64)
  status : out.status = s.status

set_option maxRecDepth 8192 in
theorem prepared_view (s : Arm64.State)
    (readable : s.mem.canRead (s.readReg64 .x2) 8 = true) : PreparedView s (prepared s) := by
  let load := runDecoded [countLoad] s
  have effect : load = (s.writeReg64 .x2 (countValue s)).advancePC := countLoad_effect s readable
  have route : prepared s = runDecoded blockGate load := nativeGate_serial s readable
  have view := blockGate_effect load
  have count : load.readReg64 .x2 = countValue s := by rw [effect]; rfl
  have stack : load.sp = s.sp := by rw [effect]; rfl
  have pc : load.pc = s.pc + 4#64 := by rw [effect]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [route, view.memory, effect]; rfl
  · rw [route, view.stack, stack]
  · change (prepared s).regs.regs 2#5 = _
    rw [route, view.registers]
    exact count
  · change (prepared s).regs.regs 1#5 = _
    rw [route, view.registers, effect]
    rfl
  · change (prepared s).regs.regs 0#5 = _
    rw [route, view.registers, effect]
    rfl
  · rw [route, view.cursor, pc, count]
    split <;> rw [BitVec.add_assoc] <;> rfl
  · rw [route, view.status, effect]; rfl

theorem returned_zero_memory (s : Arm64.State)
    (readable : s.mem.canRead (s.readReg64 .x2) 8 = true) :
    (returned s 0).mem = s.mem := by
  unfold returned
  rw [nativeReturn_effect]
  exact (prepared_view s readable).memory

private theorem readHash_word (s : Arm64.State) (i : Fin 8) :
    (inputHash s).words.get i = s.mem.read64 (hashAddress s + BitVec.ofNat 64 (8 * i.val)) := by
  fin_cases i <;> rfl

structure CompressionResult (s out : Arm64.State) (blocks : List Block) : Prop where
  hash : ∀ i : Fin 8, out.mem.read64 (hashAddress s + BitVec.ofNat 64 (8 * i.val)) =
    (compressBlocks (inputHash s) blocks).words.get i
  stack : out.sp = s.sp
  status : out.readReg64 .x0 = 0
  registers : RegisterFrame nativeSaved s out
  returns : out.pc = s.readReg64 .lr
  running : out.status = s.status
  outside : ∀ p, 640 ≤ (p - (s.sp - 640#64)).toNat → 64 ≤ (p - hashAddress s).toNat →
    out.mem.cells p = s.mem.cells p

set_option maxRecDepth 8192 in
theorem returned_result (s : Arm64.State) (blocks : List Block)
    (readable : s.mem.canRead (s.readReg64 .x2) 8 = true)
    (count : countValue s = BitVec.ofNat 64 blocks.length)
    (inputs : LoopInputs blocks (prepared s)) : CompressionResult s (returned s blocks.length) blocks := by
  let step := prepared s
  let done := computed s blocks.length
  have entry := prepared_view s readable
  have value := entry.count.trans count
  have middle := runBlocks_frame blocks step inputs value
  have digest := runBlocks_hash blocks step inputs value
  have saved := (decoded_register_frame nativeSaved nativeGate s (by decide +kernel)).trans
    (runBlocks_keepsRegisters step blocks.length)
  have keep : RegisterFrame nativeSaved s (returned s blocks.length) :=
    saved.trans (decoded_register_frame nativeSaved nativeReturn done (by decide +kernel))
  have before : inputHash step = inputHash s := by
    simp only [inputHash, digestWord, show hashAddress step = _ from entry.hash, show step.mem = _ from entry.memory]
  have retain : (returned s blocks.length).mem = done.mem := by
    unfold returned
    rw [nativeReturn_effect]
    rfl
  refine ⟨?_, ?_, ?_, keep, ?_, ?_, ?_⟩
  · intro i
    rw [retain, ← show hashAddress done = hashAddress s from middle.hash.trans entry.hash, ← readHash_word]
    exact congrArg (fun h : State => h.words.get i) (digest.trans (congrArg (fun h => compressBlocks h blocks) before))
  · unfold returned
    rw [nativeReturn_effect]
    change done.sp + 640#64 = _
    rw [show done.sp = _ from middle.stack.trans entry.stack, BitVec.sub_add_cancel]
  · unfold returned
    rw [nativeReturn_effect]
    rfl
  · unfold returned
    rw [nativeReturn_effect]
    exact saved.regs 30 (by decide)
  · unfold returned
    rw [nativeReturn_effect]
    exact (runBlocks_status blocks step inputs value).trans entry.status
  · intro p frame hash
    have cell : done.mem.cells p = step.mem.cells p :=
      middle.outside p (by rw [entry.stack]; exact frame) (by rw [entry.hash]; exact hash)
    exact (congrArg (fun m : Arm64.Memory => m.cells p) retain).trans
      (cell.trans (congrArg (fun m : Arm64.Memory => m.cells p) entry.memory))

end Crypto.SHA512Blocks.ARM64
