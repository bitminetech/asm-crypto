import Proofs.KzgVerifyCellKzgProofBatch.X86RowGate

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Rows

open Blocks (Context Installed)
open X86
open Crypto.ChaCha20.X86_64 (execute)

def next (r : Rows) (ok : Bool) : Nat :=
  if ok then (if r = .commitments then 350 else (site r).increment)
  else match r with
    | .commitments => 2359
    | .cells => Blocks.offset .restore
    | .proofs => 2366

structure Return (c : Context) (r : Rows) (ok : Bool) (s : Cpu) : Prop where
  pc : s.rip = c.base + BitVec.ofNat 64 (offset r .resultTest)
  image : Installed c s
  result : s.regs.get .rax = if ok then 0 else raw r
  live : s.ms = none
  target : canonical (s.rip + delta r) = true
  rights : Grants c r .resultTest s

variable {c : Context} {s t : Cpu} {r : Rows} {ok : Bool}

theorem Return.position (h : Return c r ok s) :
    (gated r s).rip = c.base + BitVec.ofNat 64 (next r ok) := by
  cases r <;> cases ok <;> simp (config := {decide := true})
    [gated,h.result,h.pc,raw,BitVec.add_assoc]

theorem gate_frame (r : Rows) (s : Cpu) :
    let t := gated r s
    Arrays.Keep s t ∧ t.mem = s.mem ∧ t.regs.get .rax = s.regs.get .rax := by
  cases r <;> exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

theorem Return.path (h : Return c r ok s) :
    Path c s (Native.eventsFor (resultTest r) s) (gated r s) := by
  have range : s.regs.get .rax = 0 ∨ s.regs.get .rax = raw r := by
    rw [h.result]
    split <;> simp
  rw [← gate r s h.live h.target range]
  exact replay r .resultTest s h.pc h.image h.rights

theorem Return.paired (h : Return c r ok s) (g : Return c r ok t) :
    ∃ log, Path c s log (gated r s) ∧ Path c t log (gated r t) ∧ log.length = 2 := by
  have pc := h.pc.trans g.pc.symm
  have eq : Native.eventsFor (resultTest r) s = Native.eventsFor (resultTest r) t := by
    rw [gate_log _ _ h.live,gate_log _ _ g.live,pc]
  refine ⟨_,h.path,eq.symm ▸ g.path,?_⟩
  cases r <;> rfl

#print axioms Return.position
#print axioms gate_frame
#print axioms Return.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Rows
