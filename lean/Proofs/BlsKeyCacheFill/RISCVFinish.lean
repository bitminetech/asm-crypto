import Proofs.BlsKeyCacheFill.RISCVBoundaryTrace
import Proofs.BlsKeyCacheFill.RISCVLoop

namespace Crypto.BlsKeyCacheFill.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay fragment_replay)
open Crypto.HMACSHA256.RISCV64 (frameSlot aligned_link)
open Crypto.X25519.Invert.RISCV64 (observations)

set_option maxHeartbeats 1600000
set_option maxRecDepth 20000

variable {s b : Session} {t u x : Position} {i : Nat}

def Filled (r : Request) (initial m : Arm64.Memory) :=
  ∀ j, r.active j → r.entryAt m j = reference (r.keyAt initial) r.first r.count r.capacity (r.entryAt initial) j

structure Result (s t : CPU) : Prop where
  entries : Filled (request s) s.mem t.mem
  code : t.reg 10#5 = 0#64
  stack : t.reg 2#5 = s.reg 2#5
  pc : t.pc = s.reg 1#5
  savedRegs : ∀ i : Fin 13, t.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register

theorem translated (done : (request s.origin).stop ≤ i)
    (h : Cursor (request s.origin) s.origin.mem (localCPU s u).mem i) :
    Filled (request s.cpu) s.cpu.mem u.cpu.mem := by
  have a : Filled (request s.origin) s.origin.mem (localCPU s u).mem := h.finished done
  rw [s.request_eq,Session.origin] at a
  have key := funext (local_key s s.first (request s.cpu))
  have entry := funext (local_entry s s.first (request s.cpu))
  intro j hj
  have z := a j hj
  rw [local_entry,key,entry] at z
  exact z

def exitTrace (v : CPU) := observations checkEnd v ++ observations restore (tested v)

theorem Loop.site (l : Loop s i t) (done : (request s.origin).stop ≤ i) :
    (tested (localCPU s t)).pc = s.cpu.pc+218#64 := by
  rw [(test_effect l.ready.regs s.valid l.ready.small).2.2,if_neg (Nat.not_lt.mpr done),
    l.ready.pc,BitVec.add_assoc];rfl

theorem Loop.finish (l : Loop s i t) (done : (request s.origin).stop ≤ i) :
    ∃ u, Route s t (exitTrace (localCPU s t)) u ∧ Result s.cpu u.cpu := by
  obtain ⟨h,m,_⟩ := test_effect l.ready.regs s.valid l.ready.small
  have first : Replay (imagesAt s.cpu) (localCPU s t) (observations checkEnd (localCPU s t))
      (tested (localCPU s t)) :=
    fragment_replay (fragments s.cpu).2.2.2.1 l.ready.pc l.reached.loaded l.reached.exec
      (by rw [bounds_bytes.2.2];exact ⟨rfl,trivial⟩)
  have save : Saved s.origin (tested (localCPU s t)) := by
    unfold Saved;rw [m];exact l.ready.saved
  have z := exit_effect save s.good (h.stack.trans l.ready.stack) (aligned_link _ s.res.link)
  have zm : (zeroed (tested (localCPU s t))).mem = (localCPU s t).mem := by
    rw [zero_effect];exact m
  have zs : (zeroed (tested (localCPU s t))).reg 2#5 = (layoutAt s.origin).low := by
    have step (v : CPU) : (zeroed v).reg 2#5 = v.reg 2#5 := by
      simp (config := {decide := true}) [zero_effect,CPU.put,CPU.advance,CPU.reg]
    rw [step,h.stack,l.ready.stack]
  have last := exit_path s.cpu _ (l.site done) (first.keeps_code l.reached.loaded)
    (first.keeps_exec l.reached.exec) (l.reached.restore zs zm)
  obtain ⟨u,path,vis⟩ := l.reached.retire (first.append last)
  have keep := vis.held
  rw [z.memory,zm] at keep
  exact ⟨u,path,translated done (l.ready.cursor.held s.valid keep),
    (vis.reg _).symm.trans (z.status.trans (zero_status _)),(vis.reg _).symm.trans z.stack,
    vis.pc.symm.trans z.returns,fun j => (vis.reg _).symm.trans (z.saved j)⟩

theorem exit_public (same : Public s.origin b.origin) (l : Loop s i t) (r : Loop b i x)
    (done : (request s.origin).stop ≤ i) : exitTrace (localCPU s t) = exitTrace (localCPU b x) := by
  have pc : s.cpu.pc = b.cpu.pc := same.pc
  have p : (localCPU s t).pc = (localCPU b x).pc := by rw [l.ready.pc,r.ready.pc,pc]
  have site := r.site (by rw [←same.layout];exact done)
  have q := restore_public (s := tested (localCPU s t)) (t := tested (localCPU b x))
    (by rw [l.site done,site,pc])
    (by rw [(test_effect l.ready.regs s.valid l.ready.small).1.stack,
            (test_effect r.ready.regs b.valid r.ready.small).1.stack,l.ready.stack,r.ready.stack]
        simp only [layoutAt,same.stack])
  rw [exitTrace,exitTrace,checkEnd_public p,q]

end Crypto.BlsKeyCacheFill.RISCV64
