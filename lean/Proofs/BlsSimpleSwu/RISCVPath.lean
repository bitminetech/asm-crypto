import Proofs.BlsSimpleSwu.RISCVStart
import Proofs.BlsFp2Sgn0.RISCVEqual

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 2100000
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage)
open Crypto.AES128CTR.RISCV64 (Op)

inductive Path (origin : CPU) : CPU → List (List Access) → CPU → Prop where
  | wrapper {s t ev} (run : Replay origin.pc s ev t) : Path origin s ev t
  | segment {s t ev} (i : Image) (check : CheckedSailImage i.bytes)
      (run : Crypto.P256.ModAdd.RISCV64.Linked.Replay i.bytes (i.address origin) s ev t) :
      Path origin s ev t
  | sign {s t ev} (run : BlsFp2Sgn0.RISCV64.LinkedRun (signAt origin.pc) s ev t) :
      Path origin s ev t
  | append {s t u a b} (front : Path origin s a t) (back : Path origin t b u) :
      Path origin s (a ++ b) u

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

theorem Path.stable (path : Path origin s ev t) : Stable s t := by
  induction path with
  | wrapper run => exact ⟨run.permissions, run.read⟩
  | segment _ _ run => exact stable_segment run
  | sign run => exact stable_sign run
  | append _ _ first last => exact first.trans last

theorem wrapper_path (c : Invocation base) (run : Replay base s ev t) : Path c.cpu s ev t := by
  apply Path.wrapper
  rw [c.pc]
  exact run

theorem invoke_path (a b : Invocation base) (site : CallSite)
    (h : LocalState base a.cpu s site.start) (k : LocalState base b.cpu t site.start) :
    ∃ events, events.length ≤ 6 ∧ Path a.cpu s events (entered site base s) ∧
      Path b.cpu t events (entered site base t) := by
  obtain ⟨ev,len,left,right⟩ := invoke_paired site _ _ h.cursor.pc k.cursor.pc
    (h.context.wrapper (c := a)) (k.context.wrapper (c := b))
    (h.context.executable (c := a)) (k.context.executable (c := b))
  exact ⟨ev,len,wrapper_path a left,wrapper_path b right⟩

#print axioms Stable.trans
#print axioms stable_step
#print axioms stable_segment
#print axioms stable_poly
#print axioms stable_sign
#print axioms Path.stable
#print axioms wrapper_path
#print axioms invoke_path

end Crypto.BlsSimpleSwu.RISCV64
