import Proofs.KzgBatchInverse.X86Header
import Proofs.KzgBatchInverse.X86Mul

namespace Crypto.Kzg.BatchInverse.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (Event platformState)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Kzg.FrPow.X86_64 (restrictAuthority widen_grant of_multiply abiPlatform)
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

def power (adx : Bool) (base : Val) :=
  Crypto.Kzg.FrPow.X86_64.Inverse.powerBase (receiver adx base .invert)

inductive Walk (adx : Bool) (base : Val) (a : Authority) : Cpu → List Event → Cpu → Prop where
  | main {s t es} (path : LinkedReplay (mainFamily adx base) a s es t) : Walk adx base a s es t
  | header {s t es} (path : LinkedReplay (Inversion.header (receiver adx base .invert)) a s es t) :
      Walk adx base a s es t
  | child {s t es} (path : Crypto.Kzg.FrPow.X86_64.LinkedReplay (power adx base) a s es t) :
      Walk adx base a s es t
  | append {s t u es fs} (first : Walk adx base a s es t) (last : Walk adx base a t fs u) :
      Walk adx base a s (es ++ fs) u

variable {adx : Bool} {base : Val} {a : Authority} {s t : Cpu} {es : List Event}

theorem Walk.keeps_platform (p : Walk adx base a s es t) : abiPlatform t = abiPlatform s := by
  induction p with
  | main p | header p => exact congrArg (fun x => (x.1, x.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) p.keeps_platform
  | child p => exact p.keeps_platform
  | append _ _ x y => exact y.trans x

theorem Walk.keeps_unwritable (p : Walk adx base a s es t) (ptr : Val) (no : ¬ a.writable ptr) :
    t.mem.read ptr = s.mem.read ptr := by
  induction p with
  | main p | header p => exact p.keeps_unwritable ptr no
  | child p => exact p.keeps_unwritable ptr no
  | append _ _ x y => exact y.trans x

private theorem widen {own : BorrowScope}
    (path : Crypto.Kzg.FrPow.X86_64.LinkedReplay base (restrictAuthority own a) s es t) :
    Crypto.Kzg.FrPow.X86_64.LinkedReplay base a s es t := by
  induction path with
  | nil => exact .nil _
  | step live fetched form grants _ ih => exact .step live fetched form (widen_grant grants) ih

theorem embed_inverse (c : Inversion.Call (receiver adx base .invert)) :
    Walk adx base c.child.authority c.cpu (Inversion.trace c) (Inversion.result c) :=
  .append (.header (Inversion.replay c)) (.child (widen c.child.serial_trace))

namespace Multiply
open Crypto.Kzg.FrMul.X86_64
open Crypto.ChaCha20.X86_64 (execute)

theorem native (c : Invocation base) :
    ∃ events, Replay base c.authority c.cpu program events (execute program c.cpu) := by
  have proof := native_result c.cpu base c.inputs c.stackExtent c.resultExtent c.stackResult c.returnCanonical
  have pc : c.cpu.rip = base + BitVec.ofNat 64 0 := by simpa using c.pc
  exact Crypto.Kzg.FrMul.X86_64.fragment_replay image_checked pc c.code c.codeRights
    (call_grants c.inputs c.dataRights) proof.live

theorem embed (p : Replay (receiver adx base .forward) a s program es t) :
    Walk adx base a s es t := by
  rw [← Inversion.mul_base] at p
  exact .child (of_multiply p)

theorem paired (c d : Invocation (receiver adx base .forward)) (same : PublicPointers c.cpu d.cpu) :
    ∃ es : List Event, es.length = program.length ∧
      Walk adx base c.authority c.cpu es (execute program c.cpu) ∧
      Walk adx base d.authority d.cpu es (execute program d.cpu) := by
  obtain ⟨es,left⟩ := native c
  obtain ⟨fs,right⟩ := native d
  have e := left.observes.trans ((public_trace c.inputs d.inputs same).trans right.observes.symm)
  subst fs
  exact ⟨_,left.event_count,embed left,embed right⟩

end Multiply
end Crypto.Kzg.BatchInverse.X86_64
