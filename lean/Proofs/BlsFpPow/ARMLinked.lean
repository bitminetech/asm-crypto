import Proofs.BlsFpPow.ARMPointers
import Proofs.BlsFpPow.ARMLatch
import Proofs.BlsFpMul.ARMPath
import Proofs.ARM64.LinkedExecution

namespace Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution PureOperation replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (Replay routineImage decodeAt checkStraightLine checkStraightLine_permitted
  fragment_replay call_state)

inductive Image where
  | wrapper | product

def wrapperImage := routineImage arm64Instructions

def productBase (base : Word) : Word := base + BitVec.ofInt 64 arm64MulDelta

def imageAt (base : Word) : Image → Program
  | .wrapper => wrapperImage base
  | .product => Crypto.BlsFpMul.ARM64.image (productBase base)

abbrev Checked (offset : Nat) (ops : List Instr) := checkStraightLine wrapperImage offset ops = true

set_option maxRecDepth 12000 in
theorem wrapper_fragments :
    Checked 0 inputSetup ∧ Checked 108 tableInit ∧ Checked 116 tableArgs ∧
    Checked 132 tableUpdate ∧ Checked 148 [startScan] ∧
    Checked 152 (inspect.take 3) ∧ Checked 168 [maskDigit, scanTest] ∧ Checked 176 scanLatch ∧
    Checked 184 (zeroSetup ++ [zeroJump]) ∧ Checked 224 (selectIndex ++ copyPointers ++ copy48) ∧
    Checked 272 firstLatch ∧ Checked 280 squareArgs ∧ Checked 296 squareArgs ∧
    Checked 312 squareArgs ∧ Checked 328 squareArgs ∧ Checked 344 (inspect.take 3) ∧
    Checked 360 [maskDigit, testDigit] ∧ Checked 368 (selectIndex ++ multiplyPointers) ∧
    Checked 396 roundLatch ∧ Checked 404 (outputPointers ++ copy48 ++ leave) := by
  decide +kernel

theorem wrapper_fragment {base : Word} {s : State} {offset : Nat} {ops : List Instr}
    (checked : Checked offset ops) (pc : s.pc = base + BitVec.ofNat 64 offset)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (running : (runDecoded ops s).status = .Running) :
    ∃ events, Replay (imageAt base .wrapper) s ops events (runDecoded ops s) ∧
      LinkedExecution (imageAt base) s events (runDecoded ops s) := by
  obtain ⟨events, run⟩ := fragment_replay checked pc loaded running
  exact ⟨events, run, replay_linked (routine := Image.wrapper) run (checkStraightLine_permitted checked)⟩

theorem wrapper_fetch {base : Word} {s : State} {off : Nat} {op : Instr}
    (pc : s.pc = base + BitVec.ofNat 64 off) (fits : off < 2 ^ 64)
    (decoded : decodeAt wrapperImage off = some op) : (imageAt base .wrapper).fetch s.pc = some op := by
  have relative : (s.pc - base).toNat = off := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  change ((wrapperImage base).readWordOff (s.pc - base).toNat).bind Arm64.decode = _
  rw [relative]
  exact decoded

theorem wrapper_step {base : Word} {s : State} {off : Nat} {op : Instr}
    (admitted : Crypto.ARM64.Linked.Operation op)
    (pc : s.pc = base + BitVec.ofNat 64 off) (fits : off < 2 ^ 64)
    (decoded : decodeAt wrapperImage off = some op) (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (live : s.status = .Running) (next : (execute op s).status = .Running) :
    LinkedExecution (imageAt base) s [instructionObservation op s] (execute op s) := by
  have declared := wrapper_fetch pc fits decoded
  exact LinkedExecution.step (routine := Image.wrapper) admitted live declared
    (loaded_fetch_of_fetch loaded declared) (.nil _ next)

inductive MulSite where
  | precompute | square1 | square2 | square3 | square4 | product

def MulSite.offset : MulSite → Nat
  | .precompute => 128
  | .square1 => 292
  | .square2 => 308
  | .square3 => 324
  | .square4 => 340
  | .product => 392

def MulSite.delta (site : MulSite) : Word := BitVec.ofInt 64 (arm64MulDelta - (site.offset : Int))

def MulSite.instruction (site : MulSite) : Instr := .bl site.delta

theorem MulSite.decoded (site : MulSite) : decodeAt wrapperImage site.offset = some site.instruction := by
  cases site <;> decide +kernel

theorem MulSite.target (site : MulSite) {base : Word} {s : State}
    (pc : s.pc = base + BitVec.ofNat 64 site.offset) :
    let t := execute site.instruction s
    t.pc = productBase base ∧ t.readReg64 .lr = s.pc + 4#64 ∧ t.mem = s.mem ∧
      t.sp = s.sp ∧ t.status = s.status := by
  rw [MulSite.instruction, call_state]
  refine ⟨?_, ?_, rfl, rfl, rfl⟩
  · change s.pc + site.delta = productBase base
    rw [pc, productBase, BitVec.add_assoc]
    cases site <;> rfl
  · rfl

open Crypto.BlsFpMul.ARM64 (Operands serial tableInput frameMemory saveWord untouched)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpMul (referenceValue)

structure ProductResult (s out : State) (value : Words) : Prop where
  number : value.value = referenceValue (tableInput s.mem (s.readReg64 .x1)).value
    (tableInput s.mem (s.readReg64 .x2)).value
  memory : out.mem = Crypto.BlsFpNeg.ARM64.writeWords (frameMemory s) (s.readReg64 .x0) value
  pc : out.pc = s.pc + 4#64
  stack : out.sp = s.sp
  status : out.status = s.status
  dst : out.readReg64 .x19 = s.readReg64 .x19
  exponent : out.readReg64 .x20 = s.readReg64 .x20
  index : out.readReg64 .x21 = s.readReg64 .x21
  digit : out.readReg64 .x22 = s.readReg64 .x22
  cursor : out.readReg64 .x23 = s.readReg64 .x23

def MulSite.entry (site : MulSite) (s : State) : State := execute site.instruction s

def MulSite.result (site : MulSite) (s : State) : State :=
  Crypto.BlsFpMul.ARM64.run (site.entry s)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem MulSite.product_path (site : MulSite) {base : Word} {s : State}
    (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (wrapperLoaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (productLoaded : (imageAt base .product).CodeLoaded s.mem)
    (running : s.status = .Running) (operands : Operands (site.entry s)) :
    ∃ value events, ProductResult s (site.result s) value ∧
      Replay (imageAt base .product) (site.entry s) Crypto.BlsFpMul.ARM64.code events (site.result s) ∧
      LinkedExecution (imageAt base) s (instructionObservation site.instruction s :: events) (site.result s) := by
  let t := site.entry s
  have entered := site.target pc
  change t.pc = _ ∧ t.readReg64 .lr = _ ∧ t.mem = _ ∧ t.sp = _ ∧ t.status = _ at entered
  have active : t.status = .Running := entered.2.2.2.2.trans running
  have fits : site.offset < 2 ^ 64 := by cases site <;> decide +kernel
  have edge : LinkedExecution (imageAt base) s [instructionObservation site.instruction s] t :=
    wrapper_step (.call _) pc fits site.decoded wrapperLoaded running active
  obtain ⟨value, number, memory, returned, stack, live, dst, exp, index, dig⟩ := serial t operands
  let out := site.result s
  have held := (untouched t).regs 23#5 (by decide)
  have registers (r : Reg) (other : r ≠ .lr) : t.readReg64 r = s.readReg64 r := by
    unfold t MulSite.entry MulSite.instruction
    rw [call_state]
    cases r with
    | gpr r =>
      have distinct : r ≠ 30#5 := fun h => other (by rw [h])
      simp [Reg.lr, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, distinct]
    | sp => rfl
    | xzr => rfl
  have outRunning : out.status = .Running := live.trans active
  have childAt : t.pc = productBase base + BitVec.ofNat 64 0 := by simpa using entered.1
  have childLoaded : (imageAt base .product).CodeLoaded t.mem := by rw [entered.2.2.1]; exact productLoaded
  obtain ⟨events, child⟩ := fragment_replay Crypto.BlsFpMul.ARM64.image_decodes childAt childLoaded outRunning
  have childPath := replay_linked (imageAt := imageAt base) (routine := Image.product) child Crypto.BlsFpMul.ARM64.allowedCode
  have product : ProductResult s out value := by
    have first := registers .x1 (by decide)
    have second := registers .x2 (by decide)
    refine ⟨?_, ?_, returned.trans entered.2.1, stack.trans entered.2.2.2.1,
      live.trans entered.2.2.2.2, dst.trans (registers .x19 (by decide)), exp.trans (registers .x20 (by decide)),
      index.trans (registers .x21 (by decide)), dig.trans (registers .x22 (by decide)),
      held.trans (registers .x23 (by decide))⟩
    · rwa [entered.2.2.1, first, second] at number
    · have outMemory : out.mem = Crypto.BlsFpNeg.ARM64.writeWords (frameMemory t) (t.readReg64 .x0) value := memory
      rw [outMemory, registers .x0 (by decide)]
      have saved : saveWord t = saveWord s := by
        funext j
        simp only [saveWord]
        split <;> exact registers _ (by decide)
      simp only [frameMemory, entered.2.2.1, entered.2.2.2.1, saved]
  exact ⟨value, events, product, child, edge.append childPath⟩

end Crypto.BlsFpPow.ARM64
