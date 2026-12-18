import Proofs.BlsSimpleSwu.RISCVStart
import Proofs.BlsSimpleSwu.RISCVFixed
import Proofs.BlsFp2Sgn0.RISCVEqual
import Proofs.BlsFp2Inverse.RISCVNative
import Proofs.BlsG2Uncompress.RISCVWalk

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 2100000
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage)
open Crypto.AES128CTR.RISCV64 (Op)

inductive Trail (origin : CPU) : CPU → List (List Access) → CPU → Prop where
  | wrapper {s t ev} (run : Replay origin.pc s ev t) : Trail origin s ev t
  | segment {s t ev} (i : Image) (check : CheckedSailImage i.bytes)
      (run : Crypto.P256.ModAdd.RISCV64.Linked.Replay i.bytes (i.address origin) s ev t) :
      Trail origin s ev t
  | sign {s t ev} (run : BlsFp2Sgn0.RISCV64.LinkedRun (signAt origin.pc) s ev t) :
      Trail origin s ev t
  | inverse {base : Addr} {s t ev} {c : BlsFp2Inverse.RISCV64.Invocation base}
      (addr : base = inverseAt origin.pc) (ambient : c.ambient = scope origin)
      (run : BlsFp2Inverse.RISCV64.Native c s ev t) : Trail origin s ev t
  | walk {s t ev} (run : BlsG2Uncompress.RISCV64.Walk s ev t) : Trail origin s ev t
  | append {s t u a b} (front : Trail origin s a t) (back : Trail origin t b u) :
      Trail origin s (a ++ b) u

variable {origin s t : CPU} {ev : List (List Access)} {bytes : List (Array UInt8)} {base : Addr}

structure Stable (s t : CPU) : Prop where
  perm : ∀ p, t.mem.perm p = s.mem.perm p
  read : ∀ p n, s.mem.canRead p n = true → t.mem.canRead p n = true

theorem Stable.trans {u : CPU} (a : Stable s t) (b : Stable t u) : Stable s u :=
  ⟨fun p => (b.perm p).trans (a.perm p), fun p n h => b.read p n (a.read p n h)⟩

theorem stable_step (s : CPU) (op : Op) : Stable s (op.step s) :=
  ⟨op.permissions s, op.keeps_read s⟩

theorem stable_segment (run : Crypto.P256.ModAdd.RISCV64.Linked.Replay bytes base s ev t) :
    Stable s t := by
  induction run with
  | nil => exact ⟨fun _ => rfl, fun _ _ h => h⟩
  | @step s _ op _ _ _ _ ih => exact (stable_step s op).trans ih

theorem stable_poly {ops : List Crypto.Poly1305.RISCV64.Op}
    (run : Crypto.Poly1305.RISCV64.Replay bytes base s ops ev t) : Stable s t := by
  induction run with
  | nil => exact ⟨fun _ => rfl, fun _ _ h => h⟩
  | @step s _ op _ _ _ _ _ ih => exact (stable_step s (.core op)).trans ih

theorem stable_sign (run : BlsFp2Sgn0.RISCV64.LinkedRun base s ev t) : Stable s t := by
  induction run with
  | done => exact ⟨fun _ => rfl, fun _ _ h => h⟩
  | segment _ part _ ih => exact (stable_poly part).trans ih
  | flag _ _ ih => exact ⟨ih.perm, ih.read⟩

theorem stable_power (run : BlsFpPow.RISCV64.Standard.Native base s ev t) : Stable s t := by
  induction run with
  | done => exact ⟨fun _ => rfl, fun _ _ h => h⟩
  | wrapper serial _ ih => exact Stable.trans ⟨serial.keeps_permission,serial.keeps_read⟩ ih
  | product _ _ path _ ih => exact (stable_poly path).trans ih

theorem stable_link (s : CPU) (ret dst : Addr) : Stable s { s.put 1#5 ret with pc := dst } :=
  ⟨fun _ => rfl, fun _ _ h => h⟩

theorem stable_fp_inverse {c : BlsFpInverse.RISCV64.Standard.Invocation base}
    (run : BlsFpInverse.RISCV64.Standard.Native c ev t) : Stable c.cpu t := by
  cases run with
  | call pre pow _ tail =>
    have link : Stable (BlsFpInverse.RISCV64.Standard.entered c.cpu)
        (BlsFpInverse.RISCV64.Standard.powerEntry c.cpu) :=
      stable_link _ (c.cpu.pc + 50#64) (BlsFpInverse.RISCV64.Standard.powAt c.cpu.pc)
    exact ((stable_poly pre).trans link).trans ((stable_power pow).trans (stable_poly tail))

theorem stable_inverse {c : BlsFp2Inverse.RISCV64.Invocation base}
    (run : BlsFp2Inverse.RISCV64.Native c s ev t) : Stable s t := by
  induction run with
  | empty => exact ⟨fun _ => rfl, fun _ _ h => h⟩
  | segment _ _ path => exact stable_segment path
  | inverse _ _ path => exact stable_fp_inverse path
  | append _ _ first last => exact first.trans last

theorem Trail.stable (path : Trail origin s ev t) : Stable s t := by
  induction path with
  | wrapper run => exact ⟨run.permissions, run.read⟩
  | segment _ _ run => exact stable_segment run
  | sign run => exact stable_sign run
  | inverse _ _ run => exact stable_inverse run
  | walk run => exact ⟨congrFun run.stable.permissions,run.stable.keeps_read⟩
  | append _ _ first last => exact first.trans last

structure Path (origin s : CPU) (events : List (List Access)) (t : CPU) : Prop where
  trail : Trail origin s events t
  fixed : BlsG2Uncompress.RISCV64.Fixed s t

theorem Path.stable (p : Path origin s ev t) : Stable s t := p.trail.stable

theorem Path.append {u : CPU} {tail : List (List Access)} (p : Path origin s ev t)
    (q : Path origin t tail u) : Path origin s (ev ++ tail) u :=
  ⟨p.trail.append q.trail,p.fixed.trans q.fixed⟩

theorem Path.empty (origin s : CPU) : Path origin s [] s :=
  ⟨.wrapper (.nil _),fun _ _ => rfl⟩

theorem Trail.withFixed (p : Trail origin s ev t)
    (gp : t.reg 3#5 = s.reg 3#5) (tp : t.reg 4#5 = s.reg 4#5) : Path origin s ev t := by
  refine ⟨p,?_⟩
  intro r mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact gp
  · exact tp

theorem wrapper_path (c : Invocation base) (run : Replay base s ev t)
    (ctx : Context c.cpu s) : Path c.cpu s ev t := by
  refine ⟨.wrapper ?_,run.fixed (ctx.wrapper (c := c))⟩
  rw [c.pc]
  exact run

theorem invoke_path (a b : Invocation base) (site : CallSite)
    (h : LocalState base a.cpu s site.start) (k : LocalState base b.cpu t site.start) :
    ∃ events, events.length ≤ 6 ∧ Path a.cpu s events (entered site base s) ∧
      Path b.cpu t events (entered site base t) := by
  obtain ⟨ev,len,left,right⟩ := invoke_paired site _ _ h.cursor.pc k.cursor.pc
    (h.context.wrapper (c := a)) (k.context.wrapper (c := b))
    (h.context.executable (c := a)) (k.context.executable (c := b))
  exact ⟨ev,len,wrapper_path a left h.context,wrapper_path b right k.context⟩

#print axioms Stable.trans
#print axioms stable_step
#print axioms stable_segment
#print axioms stable_poly
#print axioms stable_sign
#print axioms stable_power
#print axioms stable_link
#print axioms stable_fp_inverse
#print axioms stable_inverse
#print axioms Trail.stable
#print axioms Path.stable
#print axioms Path.append
#print axioms Path.empty
#print axioms Trail.withFixed
#print axioms wrapper_path
#print axioms invoke_path

end Crypto.BlsSimpleSwu.RISCV64
