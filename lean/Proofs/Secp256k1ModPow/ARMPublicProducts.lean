import Proofs.Secp256k1ModPow.ARMPublicFlow

namespace Crypto.Secp256k1.ModPow.ARM64

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (PublicRegisters call_observation_public)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.Poly1305.ARM64 (fragment_replay)

structure PublicLoop (s t : Arm64.State) : Prop where
  pc : s.pc = t.pc
  stack : s.sp = t.sp
  output : s.readReg64 .x19 = t.readReg64 .x19
  exponent : s.readReg64 .x20 = t.readReg64 .x20
  table : s.readReg64 .x21 = t.readReg64 .x21
  index : s.readReg64 .x22 = t.readReg64 .x22
  bits : exponentValue s = exponentValue t

theorem PublicLoop.transfer {s t u v : Arm64.State} (eq : PublicLoop s t)
    (l : Registers s u) (r : Registers t v) (pc : u.pc = v.pc)
    (left : exponentValue u = exponentValue s) (right : exponentValue v = exponentValue t) : PublicLoop u v :=
  ⟨pc, l.stack.trans (eq.stack.trans r.stack.symm),
    l.result.trans (eq.output.trans r.result.symm),
    l.exponent.trans (eq.exponent.trans r.exponent.symm),
    l.table.trans (eq.table.trans r.table.symm), l.counter.trans (eq.index.trans r.counter.symm),
    left.trans (eq.bits.trans right.symm)⟩

private theorem preparation_trace (site : ProductSite) {s t : Arm64.State} (pub : PublicLoop s t)
    (liveS : s.status = .Running) (liveT : t.status = .Running) :
    decodedEvents (prepare site.rightOffset) s = decodedEvents (prepare site.rightOffset) t := by
  have same : PublicRegisters [21#5] s t := ⟨pub.pc, pub.stack, by
    intro r h
    have e : r = 21#5 := List.mem_singleton.mp h
    subst r
    exact pub.table⟩
  cases site <;>
    exact (paired_flow (fixedRegisters [21#5] (prepare _)) same (fun h => by cases h)
      (by decide +kernel) ((ProductSite.prepare_effect _ s).status.trans liveS)
      ((ProductSite.prepare_effect _ t).status.trans liveT)).1

private theorem child_public (site : ProductSite) {s t : Arm64.State} (pub : PublicLoop s t)
    (pc : (site.callee s).pc = (site.callee t).pc) :
    PublicRegisters Crypto.P256.ModMul.ARM64.publicArgs (site.callee s) (site.callee t) := by
  rcases site.enter s with ⟨sl, sd, sa, sb, sm, _, ss, _⟩
  rcases site.enter t with ⟨tl, td, ta, tb, tm, _, ts, _⟩
  refine ⟨pc, ss.trans (pub.stack.trans ts.symm), ?_⟩
  intro r used
  simp only [Crypto.P256.ModMul.ARM64.publicArgs, List.mem_cons, List.not_mem_nil, or_false] at used
  rcases used with eq | eq | eq | eq | eq <;> subst r
  · rw [show Arm64.Reg.gpr 0#5 = .x0 from rfl, sa, ta, pub.stack]
  · rw [show Arm64.Reg.gpr 1#5 = .x1 from rfl, sb, tb, pub.stack]
  · exact sm.trans (pub.table.trans tm.symm)
  · rw [show Arm64.Reg.gpr 3#5 = .x3 from rfl, sd, td, pub.stack]
  · rw [show Arm64.Reg.gpr 30#5 = .lr from rfl, sl, tl, pub.pc]

structure ChildPreserved (s t : Arm64.State) : Prop where
  pc : t.pc = s.pc + 20#64
  regs : Registers s t
  stable : Updated s t

theorem ProductSite.preserves (site : ProductSite) (s : Arm64.State) (ready : Ready s) :
    ChildPreserved s (site.result s) := by
  obtain ⟨w, mem, _, pc, status, stack, regs⟩ := site.serial_product s (site.operands s ready)
  have kept : Registers s (site.result s) :=
    ⟨stack, status, regs ⟨0, by decide⟩, regs ⟨1, by decide⟩, regs ⟨2, by decide⟩, regs ⟨3, by decide⟩⟩
  refine ⟨pc, kept, ?_⟩
  cases site
  · exact square_update _ _ ready w kept mem
  · exact transfer_update _ _ ready w kept mem

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 22000 in
theorem ProductSite.trace_public (site : ProductSite) {base : Word} {s t : Arm64.State} (pub : PublicLoop s t)
    (pc : s.pc = base + BitVec.ofNat 64 site.prepareOffset)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (left : Ready s) (right : Ready t)
    (sCode : (imageAt base .multiply).CodeLoaded s.mem) (tCode : (imageAt base .multiply).CodeLoaded t.mem) :
    site.trace s = site.trace t ∧ PublicLoop (site.result s) (site.result t) := by
  have l := site.preserves s left
  have r := site.preserves t right
  have location (u : Arm64.State) (entry : u.pc = base + BitVec.ofNat 64 site.prepareOffset) :
      (site.callee u).pc = multiplyBase base + BitVec.ofNat 64 0 := by
    rw [site.target u base entry, multiplyBase, show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero]
  have lp := location s pc
  have rp := location t (pub.pc.symm.trans pc)
  have a := site.enter s
  have b := site.enter t
  have loadedS : (imageAt base .multiply).CodeLoaded (site.callee s).mem := a.2.2.2.2.2.1 ▸ sCode
  have loadedT : (imageAt base .multiply).CodeLoaded (site.callee t).mem := b.2.2.2.2.2.1 ▸ tCode
  obtain ⟨_, romS⟩ := fragment_replay Crypto.Ed25519.ScalarMul.ARM64.checkedCode.2 lp loadedS (l.regs.status.trans liveS)
  obtain ⟨_, romT⟩ := fragment_replay Crypto.Ed25519.ScalarMul.ARM64.checkedCode.2 rp loadedT (r.regs.status.trans liveT)
  have children := Crypto.Ed25519.ScalarMul.ARM64.publicTrace romS romT (child_public site pub (lp.trans rp.symm))
  rw [romS.decoded_events, romT.decoded_events] at children
  have front := preparation_trace site pub liveS liveT
  have sl := site.prepare_effect s
  have tl := site.prepare_effect t
  have jumps := call_observation_public site.displacement
    (sl.pc.trans ((congrArg (fun p => p + 16#64) pub.pc).trans tl.pc.symm))
    (sl.stack.trans (pub.stack.trans tl.stack.symm))
  have eq : (site.result s).pc = (site.result t).pc := by rw [l.pc, r.pc, pub.pc]
  refine ⟨?_, pub.transfer l.regs r.regs eq l.stable.exponent r.stable.exponent⟩
  unfold ProductSite.trace
  rw [decodedEvents_append, decodedEvents_append, front, children]
  change _ ++ [instructionObservation (.bl site.displacement) (site.prepared s)] ++ _ =
    _ ++ [instructionObservation (.bl site.displacement) (site.prepared t)] ++ _
  rw [jumps]

end Crypto.Secp256k1.ModPow.ARM64
