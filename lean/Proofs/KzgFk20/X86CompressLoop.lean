import Proofs.KzgFk20.X86CompressPass
import Proofs.KzgFk20.PadSpec
import Proofs.BlsG1Mul.X86InfinityTrace

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.X86_64
open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq parent_trace_append)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : Cpu} {c : Pad} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.BatchInverse (Outside Stack)
variable {op : Site} {v : Cpu}

open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {st st' : TrustedSetup} {rom : Region → Prop} {m n : Arm64.Memory}

open Crypto.Kzg.G1Fft (pointSlot)
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchInverse (Scratch)

theorem EncodingAt.start (a : w.EncodingAt b st m s e) (he : e < 128) :
    w.At b s 450 e := by simpa [he] using a.here

theorem EncodingAt.enter (a : w.EncodingAt b st m s e) (he : e < 128)
    (setup : CompressSetup rom w b m) :
    ∃ k, ToCompress rom w b st m k s (w.compressEntry s) (w.compressEvents s) e := by
  have go := (a.start he).enter_compress setup.target
  obtain ⟨keep,still⟩ := child_preserves w.layout go.store
  obtain ⟨k,data⟩ := a.data
  exact ⟨k,go,a.stable.parent go.path keep,keep,data.move w.layout.valid he.le still,he,setup⟩

theorem CompressPass.advance (a : w.CompressPass b u t fs e) (he : e < 128) (rd : w.Ready b u)
    (prev : w.StableAt m u) (data : Encoding w.req st m n (view u) e) :
    w.Ready b t ∧ w.StableAt m t ∧ Preserved w.req w.frame (view u) (view t) ∧
      Encoding w.req st m n (view t) (e+1) := by
  have keep := a.frame.keep w.layout (fun p hp => .inr (.inr (w.layout.valid.proof_inside he p hp)))
  have ready := rd.transport (fun p hp => a.path.keeps_unwritable p (fun hit => hp hit.1))
  exact ⟨ready,⟨fun p x y => (keep.frame p x y).trans (prev.frame p x y)⟩,
    keep,data.step w.layout.valid he (a.frame.keeps w.layout) a.result⟩
inductive CompressWalk (w : Session) (b : Bool) : Cpu → Events → Cpu → Prop where
  | empty (s) : CompressWalk w b s [] s
  | main {s es t} (path : w.Parent b s es t) : CompressWalk w b s es t
  | child {s u t es fs e} (enter : w.IntoCompress b s u es e) (pass : w.CompressPass b u t fs e) :
      CompressWalk w b s (es ++ fs) t
  | append {s u t es fs} (p : CompressWalk w b s es u) (q : CompressWalk w b u fs t) :
      CompressWalk w b s (es ++ fs) t

structure Encoded (w : Session) (b : Bool) (st : TrustedSetup) (m : Arm64.Memory)
    (s t : Cpu) (es : Events) (e : Nat) : Prop where
  path : w.CompressWalk b s es t
  keep : Preserved w.req w.frame (view s) (view t)
  done : w.EncodingAt b st m t e


theorem ToCompress.back (a : ToCompress rom w b st m n s u es e) (pass : w.CompressPass b u t fs e) :
    w.At b t 477 e :=
  a.launch.back pass.ret (pass.advance a.bound a.launch.ready a.stable a.data).1

theorem ToCompress.finish (a : ToCompress rom w b st m n s u es e) (pass : w.CompressPass b u t fs e) :
    w.Encoded b st m s (execute compressNext t) (es ++ fs ++ parentTrace compressNext t) (e+1) := by
  obtain ⟨_,stable,frame,data⟩ := pass.advance a.bound a.launch.ready a.stable a.data
  obtain ⟨path,after,mem⟩ := (a.back pass).follow_compressNext a.bound
  exact ⟨.append (.child a.launch pass) (.main path),(a.keep.trans frame).trans (.same mem),
    after,stable.parent path (.same mem),n,by rw [mem];exact data⟩

def encodeCost := 7 + compressBound + 3

theorem EncodingAt.pair (a : w.EncodingAt b st m s e) (g : w.EncodingAt b' st' n t e)
    (he : e < 128) (left : CompressSetup rom w b m) (right : CompressSetup rom w b' n) :
    ∃ x y es, w.Encoded b st m s x es (e+1) ∧ w.Encoded b' st' n t y es (e+1) ∧
      es.length ≤ encodeCost := by
  obtain ⟨_,l⟩ := a.enter he left
  obtain ⟨_,r⟩ := g.enter he right
  obtain ⟨events,count⟩ := (a.start he).enter_compress_pair (g.start he)
  rw [←events] at r
  obtain ⟨x,y,fs,p,q,bound⟩ := compress_pair l r
  obtain ⟨trace,len⟩ := (l.back p).compressNext_pair (r.back q) he
  refine ⟨_,execute compressNext y,_,l.finish p,?_,?_⟩
  · rw [trace];exact r.finish q
  · rw [List.length_append,List.length_append,count,len]
    exact Nat.add_le_add (Nat.add_le_add (by decide) bound) (Nat.le_refl _)

theorem EncodingAt.all_pair (a : w.EncodingAt b st m s e) (g : w.EncodingAt b' st' n t e)
    (left : CompressSetup rom w b m) (right : CompressSetup rom w b' n) (d : Nat) (total : e+d = 128) :
    ∃ x y es, w.Encoded b st m s x es 128 ∧ w.Encoded b' st' n t y es 128 ∧
      es.length ≤ d * encodeCost := by
  induction d generalizing e s t with
  | zero =>
    have eq : e = 128 := by omega
    subst e
    exact ⟨s,t,[],⟨.empty s,.same rfl,a⟩,⟨.empty t,.same rfl,g⟩,Nat.zero_le _⟩
  | succ d ih =>
    obtain ⟨_,_,_,p,q,k⟩ := a.pair g (by omega) left right
    obtain ⟨x,y,_,f,j,h⟩ := ih p.done q.done (by omega)
    refine ⟨x,y,_,⟨p.path.append f.path,p.keep.trans f.keep,f.done⟩,
      ⟨q.path.append j.path,q.keep.trans j.keep,j.done⟩,?_⟩
    rw [List.length_append,Nat.succ_mul,Nat.add_comm (d * encodeCost)]
    exact Nat.add_le_add k h

theorem EncodingAt.result (a : w.EncodingAt b st m s 128) :
    w.req.Result st m (view s) := by
  obtain ⟨_,h⟩ := a.data
  exact h.finish

#print axioms EncodingAt.all_pair
#print axioms EncodingAt.result

end Session

end Crypto.Kzg.Fk20.X86_64
