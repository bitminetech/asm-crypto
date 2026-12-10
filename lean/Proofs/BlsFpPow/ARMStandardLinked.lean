import Proofs.BlsFpPow.ARMStandardCode
import Proofs.BlsFpMul.ARMStandardPath
import Proofs.ARM64.LinkedExecution

namespace Crypto.BlsFpPow.ARM64.Standard

open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (routineImage decodeAt call_state)

inductive Image where
  | wrapper | product

def wrapperImage := routineImage Crypto.BlsFpPow.Standard.arm64Instructions

def productBase (base : Word) : Word := base + BitVec.ofInt 64 Crypto.BlsFpPow.Standard.arm64MulDelta

def imageAt (base : Word) : Image → Program
  | .wrapper => wrapperImage base
  | .product => Crypto.BlsFpMul.ARM64.StandardPublic.program (productBase base)

inductive MulSite where
  | precompute | square1 | square2 | square3 | square4 | product

def MulSite.offset : MulSite → Nat
  | .precompute => 128
  | .square1 => 292
  | .square2 => 308
  | .square3 => 324
  | .square4 => 340
  | .product => 392

def MulSite.delta (site : MulSite) : Word :=
  BitVec.ofInt 64 (Crypto.BlsFpPow.Standard.arm64MulDelta - (site.offset : Int))

def MulSite.instruction (site : MulSite) : Instr := .bl site.delta

set_option maxRecDepth 20000 in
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

open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (checkStraightLine_permitted)
open Crypto.BlsFpMul.ARM64.StandardCall (Invocation SerialFacts serialFacts pathOfRun allowedCode)

theorem wrapper_fetch {base : Word} {s : State} {off : Nat} {op : Instr}
    (pc : s.pc = base + BitVec.ofNat 64 off) (fits : off < 2 ^ 64)
    (decoded : decodeAt wrapperImage off = some op) : (imageAt base .wrapper).fetch s.pc = some op := by
  have relative : (s.pc - base).toNat = off := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  change ((wrapperImage base).readWordOff (s.pc - base).toNat).bind Arm64.decode = _
  rw [relative]
  exact decoded

theorem wrapper_call {base : Word} {s : State} (site : MulSite)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (live : s.status = .Running) :
    LinkedExecution (imageAt base) s [instructionObservation site.instruction s]
      (execute site.instruction s) := by
  have fits : site.offset < 2 ^ 64 := by cases site <;> decide +kernel
  have fetched := wrapper_fetch pc fits site.decoded
  have next : (execute site.instruction s).status = .Running := (site.target pc).2.2.2.2.trans live
  exact LinkedExecution.step (routine := Image.wrapper) (.call _) live fetched
    (loaded_fetch_of_fetch loaded fetched) (.nil _ next)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
/-- This bridge assumes the caller has established the staged child invocation;
its construction from power-loop resources is a separate obligation. -/
theorem MulSite.child_path {base : Word} {s : State} (site : MulSite)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running)
    (child : Invocation (productBase base)) (entry : child.cpu = execute site.instruction s) :
    ∃ result events,
      SerialFacts child (Crypto.BlsFpMul.ARM64.StandardCall.run child.cpu) result ∧
      LinkedExecution (imageAt base) s (instructionObservation site.instruction s :: events)
        (Crypto.BlsFpMul.ARM64.StandardCall.run child.cpu) := by
  obtain ⟨result, facts⟩ := serialFacts child
  obtain ⟨events, path⟩ := pathOfRun child facts.running
  have callee := replay_linked (imageAt := imageAt base) (routine := Image.product) path allowedCode
  have call := wrapper_call site pc loaded live
  rw [← entry] at call
  exact ⟨result, events, facts, call.append callee⟩

abbrev Checked (offset : Nat) (ops : List Instr) :=
  Crypto.Poly1305.ARM64.checkStraightLine wrapperImage offset ops = true

theorem wrapper_fragment {base : Word} {s : State} {offset : Nat} {ops : List Instr}
    (checked : Checked offset ops) (pc : s.pc = base + BitVec.ofNat 64 offset)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (running : (runDecoded ops s).status = .Running) :
    ∃ events, Crypto.Poly1305.ARM64.Replay (imageAt base .wrapper) s ops events (runDecoded ops s) ∧
      LinkedExecution (imageAt base) s events (runDecoded ops s) := by
  obtain ⟨events, run⟩ := Crypto.Poly1305.ARM64.fragment_replay checked pc loaded running
  exact ⟨events, run, replay_linked (routine := Image.wrapper) run
    (Crypto.Poly1305.ARM64.checkStraightLine_permitted checked)⟩

end Crypto.BlsFpPow.ARM64.Standard
