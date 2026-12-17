import Proofs.KzgFk20.ARMLinearArgs
import Proofs.KzgFk20.ARMFill
import Proofs.KzgFk20.PadSpec

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : State} {c : Pad} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.G1Fft (pointSlot)
open Crypto.ARM64.Imported (caller_region_write)
abbrev order (w : Session) := w.base + BitVec.ofInt 64 (Image.arm64OrderDelta)
abbrev count (w : Session) := w.base + BitVec.ofInt 64 (Image.arm64CountDelta)
abbrev stride (w : Session) := w.base + BitVec.ofInt 64 (Image.arm64StrideDelta)

theorem Ready.write_headers (h : w.Ready b s) (e : Nat) :
    s.mem.canWrite w.req.length.base 8 = true ∧
    s.mem.canWrite (w.req.arena e).base 8 = true := by
  have v := w.layout.valid
  constructor
  · simpa using caller_region_write _ _ v.length (fun p hp => h.write p (.inl (.inl (v.length_inside p hp)))) 0 8
      (by change 0+8 ≤ 8;decide)
  · simpa using caller_region_write _ _ (v.arena e) (fun p hp => h.write p (.inl (.inl (v.arena_inside e p hp)))) 0 8
      (by change 0+8 ≤ G1Lincomb.required (width e);unfold G1Lincomb.required;omega)

structure LinearReady (w : Session) (s : State) (e : Nat) : Prop where
  regs : Iteration w.req w.frame w.base 152 (e+1) s
  arg0 : s.readReg64 .x0 = (w.req.combination e).points
  arg1 : s.readReg64 .x1 = (w.req.combination e).scalars
  arg2 : s.readReg64 .x2 = (w.req.combination e).count
  arg3 : s.readReg64 .x3 = (w.req.combination e).work
  arg4 : s.readReg64 .x4 = (w.req.combination e).result

theorem At.prepare_linear (a : w.At b s 80 (e+1)) (he : e < 63) :
    LinearReady w (runDecoded linearArgs s) e ∧
    view (runDecoded linearArgs s) = Fk20.mark w.req e (view s) := by
  have h := a.mark
  have wri := a.ready.write_headers e
  obtain ⟨p0,p1,p2,p3,p4,pos,mem,stack,live,settings,coeff,work,result,proofs,points,idx⟩ := linearArgs_effect s (by rw [h.work];exact wri.1) (by rw [h.work];exact wri.2)
  refine ⟨⟨⟨⟨⟨stack.trans h.stack,live.trans h.live,settings.trans h.settings,coeff.trans h.coeff,work.trans h.work,result.trans h.result,proofs.trans h.proofs⟩,points.trans h.points⟩,?_,idx.trans h.index⟩,?_,?_,?_,?_,?_⟩,?_⟩
  · rw [pos,h.pc,BitVec.add_assoc];rfl
  · rw [p0,h.settings];rfl
  · rw [p1,h.coeff,h.index,shift_offset];rfl
  · rw [p2,h.work];rfl
  · rw [p3,h.work];rfl
  · rw [p4,h.points,h.index,word_prev,point_offset];rfl
  · unfold view;rw [mem,h.work,h.index,shift_width he,shift_size];rfl

structure RootsReady (w : Session) (s : State) (e : Nat) : Prop where
  regs : Iteration w.req w.frame w.base 296 e s
  arg0 : s.readReg64 .x0 = w.order
  arg1 : s.readReg64 .x1 = w.req.roots.base

theorem At.prepare_roots (a : w.At b s 280 e) :
    RootsReady w (runDecoded rootsArgs s) e ∧
    view (runDecoded rootsArgs s) = view s := by
  have h := a.mark
  obtain ⟨p0,p1,pos,mem,stack,live,settings,coeff,work,result,proofs,points,idx⟩ := rootsArgs_effect s
  refine ⟨⟨⟨⟨⟨stack.trans h.stack,live.trans h.live,settings.trans h.settings,coeff.trans h.coeff,work.trans h.work,result.trans h.result,proofs.trans h.proofs⟩,points.trans h.points⟩,?_,idx.trans h.index⟩,?_,?_⟩,?_⟩
  · rw [pos,h.pc,BitVec.add_assoc];rfl
  · rw [p0,h.pc,BitVec.add_assoc];rfl
  · rw [p1,h.work];rfl
  · unfold view;rw [mem]

structure FftReady (w : Session) (s : State) (e : Nat) : Prop where
  regs : Iteration w.req w.frame w.base 316 e s
  arg0 : s.readReg64 .x0 = w.req.points.base
  arg1 : s.readReg64 .x1 = w.count
  arg2 : s.readReg64 .x2 = w.req.roots.base

theorem At.prepare_fft (a : w.At b s 300 e) :
    FftReady w (runDecoded fftArgs s) e ∧
    view (runDecoded fftArgs s) = view s := by
  have h := a.mark
  obtain ⟨p0,p1,p2,pos,mem,stack,live,settings,coeff,work,result,proofs,points,idx⟩ := fftArgs_effect s
  refine ⟨⟨⟨⟨⟨stack.trans h.stack,live.trans h.live,settings.trans h.settings,coeff.trans h.coeff,work.trans h.work,result.trans h.result,proofs.trans h.proofs⟩,points.trans h.points⟩,?_,idx.trans h.index⟩,?_,?_,?_⟩,?_⟩
  · rw [pos,h.pc,BitVec.add_assoc];rfl
  · exact p0.trans h.points
  · rw [p1,h.pc,BitVec.add_assoc];rfl
  · rw [p2,h.work];rfl
  · unfold view;rw [mem]

structure ReversalReady (w : Session) (s : State) (e : Nat) : Prop where
  regs : Iteration w.req w.frame w.base 332 e s
  arg0 : s.readReg64 .x0 = w.req.points.base
  arg1 : s.readReg64 .x1 = w.count
  arg2 : s.readReg64 .x2 = w.stride

theorem At.prepare_reversal (a : w.At b s 320 e) :
    ReversalReady w (runDecoded reversalArgs s) e ∧
    view (runDecoded reversalArgs s) = view s := by
  have h := a.mark
  obtain ⟨p0,p1,p2,pos,mem,stack,live,settings,coeff,work,result,proofs,points,idx⟩ := reversalArgs_effect s
  refine ⟨⟨⟨⟨⟨stack.trans h.stack,live.trans h.live,settings.trans h.settings,coeff.trans h.coeff,work.trans h.work,result.trans h.result,proofs.trans h.proofs⟩,points.trans h.points⟩,?_,idx.trans h.index⟩,?_,?_,?_⟩,?_⟩
  · rw [pos,h.pc,BitVec.add_assoc];rfl
  · exact p0.trans h.points
  · rw [p1,h.pc,BitVec.add_assoc];rfl
  · rw [p2,h.pc,BitVec.add_assoc];rfl
  · unfold view;rw [mem]

structure CompressReady (w : Session) (s : State) (e : Nat) : Prop where
  regs : Iteration w.req w.frame w.base 356 e s
  arg0 : s.readReg64 .x0 = (pointSlot w.req.points e).base
  arg1 : s.readReg64 .x1 = (proofSlot w.req.out e).base

theorem At.prepare_compress (a : w.At b s 340 e) :
    CompressReady w (runDecoded compressArgs s) e ∧
    view (runDecoded compressArgs s) = view s := by
  have h := a.mark
  obtain ⟨p0,p1,pos,mem,stack,live,settings,coeff,work,result,proofs,points,idx⟩ := compressArgs_effect s
  refine ⟨⟨⟨⟨⟨stack.trans h.stack,live.trans h.live,settings.trans h.settings,coeff.trans h.coeff,work.trans h.work,result.trans h.result,proofs.trans h.proofs⟩,points.trans h.points⟩,?_,idx.trans h.index⟩,?_,?_⟩,?_⟩
  · rw [pos,h.pc,BitVec.add_assoc];rfl
  · rw [p0,h.points,h.index,point_offset]
  · rw [p1,h.proofs,h.index,proof_offset]
  · unfold view;rw [mem]

end Session

end Crypto.Kzg.Fk20.ARM64
