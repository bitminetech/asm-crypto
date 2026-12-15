import Proofs.BlsEthAggregatePubkeys.X86ADXReady
import Proofs.BlsEthAggregatePubkeys.X86Finish

namespace Crypto.BlsEthAggregatePubkeys.X86_64.ADX
open Crypto.BlsSkToPk.X86_64 (widen)
open Crypto.BlsSkToPk.X86_64.ADX (point_read)
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.BlsG1Compress.X86_64.ADX (SerialResult affineEntry Caller SamePublic linked clip completed_pair
  instructionBound skIndex sk_address LinkedForm)
set_option maxRecDepth 23000
set_option maxHeartbeats 2500000

def Preserved (base : Val) (s t : Cpu) :=
  ∀ p, ¬(BlsG1Compress.X86_64.ADX.scope base s).exclusive p → t.mem.read p = s.mem.read p

theorem protected_pair {base : Val} (a b : Caller base) (same : BlsG1Compress.X86_64.ADX.SamePublic a.cpu b.cpu) :
    ∃ x y events, events.length ≤ BlsG1Compress.X86_64.ADX.instructionBound ∧
      LinkedReplay (linked base (affineEntry a.cpu)) a.authority a.cpu events x ∧
      LinkedReplay (linked base (affineEntry b.cpu)) b.authority b.cpu events y ∧
      SerialResult a.cpu x ∧ SerialResult b.cpu y ∧ Preserved base a.cpu x ∧ Preserved base b.cpu y := by
  obtain ⟨x,y,e,h,p,q,r,t⟩ := completed_pair (clip a) (clip b) same
  exact ⟨x,y,e,h,widen p (fun _ z => z.1) (fun _ z => z.1) (fun _ z => z.1),
    widen q (fun _ z => z.1) (fun _ z => z.1) (fun _ z => z.1),r,t,
    fun z outside => p.keeps_unwritable z (fun w => outside w.2),
    fun z outside => q.keeps_unwritable z (fun w => outside w.2)⟩


variable {base : Val} {s t u v : Cpu} {a : Authority}

theorem change_index {x y : Cpu} {es}
    (eq : ∀ i : Crypto.BlsG1Compress.X86_64.ADX.Image, i.address (compressBase base) u = i.address (compressBase base) v)
    (z : LinkedReplay (linked (compressBase base) u) a x es y) :
    LinkedReplay (linked (compressBase base) v) a x es y := by
    induction z with
    | nil => exact .nil _
    | @step before after image op data tail live fetched form seen grants step ih =>
      have addr : (linked (compressBase base) v).address image =
          (linked (compressBase base) u).address image := (eq image).symm
      have decoder : (linked (compressBase base) v).decoder image =
          (linked (compressBase base) u).decoder image := by cases image <;> rfl
      refine LinkedReplay.step (r := image) live ?_ ?_ ?_ grants ih
      · rw [addr,decoder];exact fetched
      · change LinkedForm u image op at form
        change LinkedForm v image op
        cases form with
        | wrapper x => exact LinkedForm.wrapper x
        | affine x => exact LinkedForm.affine x
        | affineCall x => exact LinkedForm.affineCall x
        | affineField x => exact LinkedForm.affineField x
        | toBytes x => exact LinkedForm.toBytes x
        | signBit x => exact LinkedForm.signBit x
      · cases image <;> exact seen

theorem reindex (r : Resources true base a s) (h : AtCompress base s t) {e}
    (p : LinkedReplay (linked (compressBase base) (affineEntry t)) a t e u) :
    LinkedReplay (family true base (index true base s)) a t e u := by
  apply embed_compress (adx := true)
  have eq := sameIndex r h
  change (affineEntry t).rip = (affineEntry (skIndex (compressBase base) s)).rip at eq
  exact change_index (fun i => sk_address eq i) p

theorem delivered (r : Resources true base a s) (h : AtCompress base s t) (ok : status (list s) = 0#64)
    (v : SerialResult t u) (keep : Preserved (compressBase base) t u) :
    Exit base s (execute success u) := by
  obtain ⟨val,mem,sp,pc,live⟩ := success_effect u v.live
  have ret : u.rip = base+47#64 := v.returns.trans h.link
  have st : u.regs.get .rsp = t.regs.get .rsp+8#64 := v.stack
  have parts := parts r h
  refine ⟨by rw [pc,ret,BitVec.add_assoc];rfl,by rw [sp,st,h.stack];bv_omega,live,
    by rw [val,ok],⟨?_,?_⟩,?_⟩
  · intro bytes expected
    have z := h.value
    rw [← point_read,expected,Except.ok.injEq] at z
    rw [mem,z,← parts.2.2.2]
    exact v.value
  · intro bad
    rw [ok] at bad
    exact False.elim (bad rfl)
  · intro p hit
    rw [mem]
    refine (keep p ?_).trans (h.saved p hit)
    have fit : 3160+48 ≤ (layoutAt s).bytes := by change _ ≤ 3208;decide
    rintro (x|x)
    · rw [parts.2.2.2] at x
      exact r.outputAway p x (.inr (r.good.inside _ _ fit p hit))
    · rw [parts.1] at x
      exact r.good.separate 1616 1384 _ _ (by decide) fit p ⟨x,hit⟩

end Crypto.BlsEthAggregatePubkeys.X86_64.ADX
