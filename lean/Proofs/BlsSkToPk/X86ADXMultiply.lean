import Proofs.BlsSkToPk.X86Prefix
import Proofs.BlsSkToPk.X86ADXMulCaller
namespace Crypto.BlsSkToPk.X86_64.ADX
open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Mul.Standard.X86_64 (ScalarPublic ScalarResult)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.BlsG1Mul.Standard.X86_64.ADX (SkStatic traceBound scalar_serial_pair Call imageAt literalAt)
set_option maxRecDepth 18000
set_option maxHeartbeats 5500000

structure MulResources (base : Val) (a : Authority) (s : Cpu) : Prop where
  start : Prefix base a s
  data : SkStatic (mulBase base) s a
  apart : ∀ p, imageAt (mulBase base) p ∨ literalAt (mulBase base) p → ¬(layoutAt s).area.Contains p

variable {base : Val} {a b : Authority} {s t x y : Cpu}

theorem mul_pair (r : MulResources base a s) (w : MulResources base b t)
    (h : AtMul base s x) (k : AtMul base t y)
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ u v, ∃ (e : List Crypto.X86_64.Event), e.length = traceBound ∧
      (∀ i, LinkedReplay (family base i) a x e u) ∧ (∀ i, LinkedReplay (family base i) b y e v) ∧
      ScalarResult x u (product (key s)) ∧ ScalarResult y v (product (key t)) := by
  have low : layoutAt s = layoutAt t := by rw [layoutAt,layoutAt,sp]
  have same : ScalarPublic x y := ⟨by rw [h.stack,k.stack,low],by rw [h.point,k.point,low],
    by rw [h.scalar,k.scalar,low],by rw [h.result,k.result,low],by rw [h.link,k.link]⟩
  let c := r.data.caller h r.start.parser r.start.live r.apart (r.start.rights.code 311 (by decide +kernel)).1
  let d := w.data.caller k w.start.parser w.start.live w.apart (w.start.rights.code 311 (by decide +kernel)).1
  obtain ⟨xv,xk⟩ := h.values r.start.parser.space
  obtain ⟨yv,yk⟩ := k.values w.start.parser.space
  obtain ⟨u,v,e,p,q,f,g,len⟩ := scalar_serial_pair x y c.serial d.serial same _ _ xv yv
  have scalar (z : Cpu) (ptr : Val) : readLimbs z.mem ptr =
      Crypto.P256.ModAdd.ARM64.readLimbs (byteView z.mem) ptr := by
    simp only [readLimbs,Crypto.P256.ModAdd.ARM64.readLimbs,byteView_read64]
  rw [scalar,xk] at f
  rw [scalar,yk] at g
  exact ⟨u,v,e,len,fun _ => embed_multiply (widen p (fun _ z => z.1) (fun _ z => z.1) (fun _ z => z.1)),
    fun _ => embed_multiply (widen q (fun _ z => z.1) (fun _ z => z.1) (fun _ z => z.1)),f,g⟩

end Crypto.BlsSkToPk.X86_64.ADX
