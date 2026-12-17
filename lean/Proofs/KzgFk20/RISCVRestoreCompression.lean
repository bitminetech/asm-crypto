import Proofs.KzgFk20.RISCVRestoreAffine
import Proofs.BlsG1Compress.RISCVAmbientSchedule

set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 24000
namespace Crypto.BlsG1Compress.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFp6Mul.RISCV64 (view restore_replay)
open Crypto.BlsFpSqrt.RISCV64.Standard (restore_poly)
open Crypto.Poly1305.RISCV64 (Op)

structure Restored {base : Addr} (c : Caller base) (s t : CPU) (es : List (List Access)) (u : CPU) : Prop where
  path : FullPath base c.cpu s es u
  clipped : t = view (scope base c.cpu) u
  frame : ∀ p, ¬(scope base c.cpu).exclusive p → u.mem.cells p = s.mem.cells p

theorem Restored.append {base : Addr} {c : Caller base} {s t u a b : CPU} {es fs}
    (x : Restored c s a es t) (y : Restored c t b fs u) : Restored c s b (es ++ fs) u :=
  ⟨.append x.path y.path,y.clipped,fun p h => (y.frame p h).trans (x.frame p h)⟩

theorem restoreWrapper {base : Addr} (c : Caller base) {s t serial : CPU} {es}
    (path : Crypto.P256.ModAdd.RISCV64.Linked.Replay riscvInstructions base s es t)
    (seen : s = view (scope base c.cpu) serial) : ∃ u, Restored c serial t es u := by
  obtain ⟨u,p,e,h⟩ := restore_replay path serial seen
  exact ⟨u,.wrapper p,e,h⟩

theorem restoreField {base : Addr} (c : Caller base) (i : Image) {s t serial : CPU} {es} {ops : List Op}
    (path : Crypto.Poly1305.RISCV64.Replay i.bytes (i.address base c.cpu) s ops es t)
    (seen : s = view (scope base c.cpu) serial) : ∃ u, Restored c serial t es u := by
  obtain ⟨u,p,e,h⟩ := restore_poly path serial seen
  exact ⟨u,.field i p,e,h⟩


theorem BytesNative.restoreFieldPath {base : Addr} (c : Caller base) {child : Crypto.BlsFpToBytes.RISCV64.StandardCall.Invocation (Callee.toBytes.base base)}
    {entry p q r s out serial : CPU} {a b d e f : List (List Access)}
    (run : BytesNative child entry a b d e f p q r s out)
    (seen : entry = view (scope base c.cpu) serial) :
    ∃ u, Restored c serial out (Crypto.BlsFpToBytes.RISCV64.StandardCall.events a b d e f) u := by
  obtain ⟨v0,p0⟩ := restoreField c (.toBytes .wrapper) run.start seen
  obtain ⟨v1,p1⟩ := restoreField c (.toBytes (.child .canonical)) run.before p0.clipped
  obtain ⟨v2,p2⟩ := restoreField c (.toBytes (.child .multiply)) run.product p1.clipped
  obtain ⟨v3,p3⟩ := restoreField c (.toBytes (.child .canonical)) run.after p2.clipped
  obtain ⟨v4,p4⟩ := restoreField c (.toBytes .wrapper) run.finish p3.clipped
  refine ⟨v4,?_⟩
  simpa only [Crypto.BlsFpToBytes.RISCV64.StandardCall.events,List.append_assoc] using ((((p0.append p1).append p2).append p3).append p4)

theorem SignNative.restoreFieldPath {base : Addr} (c : Caller base) {child : Crypto.BlsFpSignBit.RISCV64.StandardCall.Invocation (Callee.signBit.base base)}
    {entry p q r s out serial : CPU} {a b d e f : List (List Access)}
    (run : SignNative child entry a b d e f p q r s out)
    (seen : entry = view (scope base c.cpu) serial) :
    ∃ u, Restored c serial out (Crypto.BlsFpSignBit.RISCV64.StandardCall.events a b d e f) u := by
  obtain ⟨v0,p0⟩ := restoreField c (.signBit .wrapper) run.start seen
  obtain ⟨v1,p1⟩ := restoreField c (.signBit (.child .canonical)) run.before p0.clipped
  obtain ⟨v2,p2⟩ := restoreField c (.signBit (.child .multiply)) run.product p1.clipped
  obtain ⟨v3,p3⟩ := restoreField c (.signBit (.child .canonical)) run.after p2.clipped
  obtain ⟨v4,p4⟩ := restoreField c (.signBit .wrapper) run.finish p3.clipped
  refine ⟨v4,?_⟩
  simpa only [Crypto.BlsFpSignBit.RISCV64.StandardCall.events,List.append_assoc] using ((((p0.append p1).append p2).append p3).append p4)

theorem restoreCompression {base : Addr} (c : Caller base) {e : Events} {aff bytes sign : CPU}
    (run : SerialPath (clip c) e aff bytes sign) :
    ∃ u, Restored c c.cpu (returned (emitted sign)) e.all u := by
  obtain ⟨s,p⟩ := restoreWrapper c (serial := c.cpu) run.head rfl
  let child := affineInvocation (clip c)
  have ambient : child.ambient = scope base c.cpu := affineInvocation_scope (clip c)
  have eq : child.cpu = view child.ambient s := by rw [affineInvocation_cpu,ambient];exact p.clipped
  obtain ⟨t,raw,clipped,frame⟩ := Crypto.BlsG1Affine.RISCV64.Ambient.restoreFkAffine run.affine eq
  have q : Restored c s aff e.affine t :=
    ⟨.affine child.pc raw,by simpa only [ambient] using clipped,by simpa only [ambient] using frame⟩
  obtain ⟨_,r⟩ := restoreWrapper c run.bytesCall q.clipped
  obtain ⟨_,_,_,_,_,_,_,_,_,h₁,path₁⟩ := run.bytesPath
  obtain ⟨_,x⟩ := path₁.restoreFieldPath c r.clipped
  obtain ⟨_,y⟩ := restoreWrapper c run.signCall x.clipped
  obtain ⟨_,_,_,_,_,_,_,_,_,h₂,path₂⟩ := run.signPath
  obtain ⟨_,z⟩ := path₂.restoreFieldPath c y.clipped
  obtain ⟨out,last⟩ := restoreWrapper c run.tail z.clipped
  refine ⟨out,?_⟩
  simpa only [Events.all,h₁,h₂,List.append_assoc] using ((((((p.append q).append r).append x).append y).append z).append last)

#print axioms restoreCompression
end Crypto.BlsG1Compress.RISCV64
