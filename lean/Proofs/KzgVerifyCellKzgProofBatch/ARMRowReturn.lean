import Proofs.KzgVerifyCellKzgProofBatch.ARMRowGate

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Rows

open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def next (r : Rows) (ok : Bool) : Nat :=
  if ok then (if r = .commitments then 336 else (site r).increment)
  else match r with
    | .commitments => 1888
    | .cells => Blocks.offset .restore
    | .proofs => 1896

structure Return (c : Context) (r : Rows) (ok : Bool) (s : State) : Prop where
  pc : s.pc = c.base + BitVec.ofNat 64 (offset r .resultTest)
  image : Installed c s
  result : s.readReg64 .x0 = if ok then 0 else raw r
  live : s.status = .Running

variable {c : Context} {s t : State} {r : Rows} {ok : Bool}

theorem Return.position (h : Return c r ok s) :
    (gated r s).pc = c.base + BitVec.ofNat 64 (next r ok) := by
  cases r <;> cases ok <;> simp (config := {decide := true})
    [gated,State.setPC,h.result,h.pc,raw,BitVec.add_assoc]

theorem gate_frame (r : Rows) (s : State) :
    let t := gated r s
    Arrays.Keep s t ∧ t.mem = s.mem ∧ t.readReg64 .x0 = s.readReg64 .x0 ∧
    t.readReg64 .x27 = s.readReg64 .x27 ∧ t.readReg64 .x28 = s.readReg64 .x28 := by
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

theorem Return.path (h : Return c r ok s) :
    Path c s (decodedEvents (resultTest r) s) (gated r s) := by
  rw [← gate]
  apply replay r .resultTest s h.pc h.image
  change (runDecoded (resultTest r) s).status = _
  rw [gate]
  exact h.live

theorem Return.paired (h : Return c r ok s) (g : Return c r ok t) (sp : s.sp = t.sp) :
    ∃ log, Path c s log (gated r s) ∧ Path c t log (gated r t) ∧ log.length = 1 := by
  have pc := h.pc.trans g.pc.symm
  have eq : decodedEvents (resultTest r) s = decodedEvents (resultTest r) t := by
    rw [gate_log,gate_log,pc,sp,h.position,g.position]
  refine ⟨_,h.path,eq.symm ▸ g.path,?_⟩
  cases r <;> rfl

#print axioms Return.position
#print axioms gate_frame
#print axioms Return.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Rows
