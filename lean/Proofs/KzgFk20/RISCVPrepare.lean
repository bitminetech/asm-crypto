import Proofs.KzgFk20.RISCVLinearArgs
import Proofs.KzgFk20.RISCVFill
import Proofs.KzgFk20.PadSpec

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.RISCV64
open Crypto.RISCV64 (CPU Access Addr)
open Crypto.X25519.Invert.RISCV64 (execute scalar Op observations DataGrants)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : CPU} {c : Pad} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.G1Fft (pointSlot)
open Crypto.ARM64.Imported (caller_region_write)
abbrev order (w : Session) := w.base + BitVec.ofInt 64 (Image.riscvOrderDelta)
abbrev count (w : Session) := w.base + BitVec.ofInt 64 (Image.riscvCountDelta)
abbrev stride (w : Session) := w.base + BitVec.ofInt 64 (Image.riscvStrideDelta)

structure LinearReady (w : Session) (s : CPU) (e : Nat) : Prop where
  regs : Iteration w.req w.frame w.base 140 (e+1) s
  arg0 : s.reg 10#5 = (w.req.combination e).points
  arg1 : s.reg 11#5 = (w.req.combination e).scalars
  arg2 : s.reg 12#5 = (w.req.combination e).count
  arg3 : s.reg 13#5 = (w.req.combination e).work
  arg4 : s.reg 14#5 = (w.req.combination e).result

theorem At.prepare_linear (a : w.At b s 64 (e+1)) (he : e < 63) :
    LinearReady w (execute linearArgs s) e ∧
    view (execute linearArgs s) = Fk20.mark w.req e (view s) := by
  have h := a.mark
  obtain ⟨p0,p1,p2,p3,p4,pos,mem,stack,live,settings,coeff,work,result,proofs,points,idx⟩ := linearArgs_effect s
  refine ⟨⟨⟨⟨⟨stack.trans h.stack,trivial,settings.trans h.settings,coeff.trans h.coeff,work.trans h.work,result.trans h.result,proofs.trans h.proofs⟩,points.trans h.points⟩,?_,idx.trans h.index⟩,?_,?_,?_,?_,?_⟩,?_⟩
  · rw [pos,h.pc,BitVec.add_assoc];rfl
  · rw [p0,h.settings];rfl
  · rw [p1,h.coeff,h.index,shift_offset];rfl
  · rw [p2,h.work];rfl
  · rw [p3,h.work];rfl
  · rw [p4,h.points,h.index,word_prev,point_offset];rfl
  · unfold view;rw [mem,h.work,h.index,shift_width he,shift_size];rfl

structure RootsReady (w : Session) (s : CPU) (e : Nat) : Prop where
  regs : Iteration w.req w.frame w.base 288 e s
  arg0 : s.reg 10#5 = w.order
  arg1 : s.reg 11#5 = w.req.roots.base

theorem At.prepare_roots (a : w.At b s 266 e) :
    RootsReady w (execute rootsArgs s) e ∧
    view (execute rootsArgs s) = view s := by
  have h := a.mark
  obtain ⟨p0,p1,pos,mem,stack,live,settings,coeff,work,result,proofs,points,idx⟩ := rootsArgs_effect s
  refine ⟨⟨⟨⟨⟨stack.trans h.stack,trivial,settings.trans h.settings,coeff.trans h.coeff,work.trans h.work,result.trans h.result,proofs.trans h.proofs⟩,points.trans h.points⟩,?_,idx.trans h.index⟩,?_,?_⟩,?_⟩
  · rw [pos,h.pc,BitVec.add_assoc];rfl
  · rw [p0,h.pc,BitVec.add_assoc];rfl
  · rw [p1,h.work];rfl
  · unfold view;rw [mem]

structure FftReady (w : Session) (s : CPU) (e : Nat) : Prop where
  regs : Iteration w.req w.frame w.base 314 e s
  arg0 : s.reg 10#5 = w.req.points.base
  arg1 : s.reg 11#5 = w.count
  arg2 : s.reg 12#5 = w.req.roots.base

theorem At.prepare_fft (a : w.At b s 292 e) :
    FftReady w (execute fftArgs s) e ∧
    view (execute fftArgs s) = view s := by
  have h := a.mark
  obtain ⟨p0,p1,p2,pos,mem,stack,live,settings,coeff,work,result,proofs,points,idx⟩ := fftArgs_effect s
  refine ⟨⟨⟨⟨⟨stack.trans h.stack,trivial,settings.trans h.settings,coeff.trans h.coeff,work.trans h.work,result.trans h.result,proofs.trans h.proofs⟩,points.trans h.points⟩,?_,idx.trans h.index⟩,?_,?_,?_⟩,?_⟩
  · rw [pos,h.pc,BitVec.add_assoc];rfl
  · exact p0.trans h.points
  · rw [p1,h.pc,BitVec.add_assoc];rfl
  · rw [p2,h.work];rfl
  · unfold view;rw [mem]

structure ReversalReady (w : Session) (s : CPU) (e : Nat) : Prop where
  regs : Iteration w.req w.frame w.base 336 e s
  arg0 : s.reg 10#5 = w.req.points.base
  arg1 : s.reg 11#5 = w.count
  arg2 : s.reg 12#5 = w.stride

theorem At.prepare_reversal (a : w.At b s 318 e) :
    ReversalReady w (execute reversalArgs s) e ∧
    view (execute reversalArgs s) = view s := by
  have h := a.mark
  obtain ⟨p0,p1,p2,pos,mem,stack,live,settings,coeff,work,result,proofs,points,idx⟩ := reversalArgs_effect s
  refine ⟨⟨⟨⟨⟨stack.trans h.stack,trivial,settings.trans h.settings,coeff.trans h.coeff,work.trans h.work,result.trans h.result,proofs.trans h.proofs⟩,points.trans h.points⟩,?_,idx.trans h.index⟩,?_,?_,?_⟩,?_⟩
  · rw [pos,h.pc,BitVec.add_assoc];rfl
  · exact p0.trans h.points
  · rw [p1,h.pc,BitVec.add_assoc];rfl
  · rw [p2,h.pc,BitVec.add_assoc];rfl
  · unfold view;rw [mem]

structure CompressReady (w : Session) (s : CPU) (e : Nat) : Prop where
  regs : Iteration w.req w.frame w.base 362 e s
  arg0 : s.reg 10#5 = (pointSlot w.req.points e).base
  arg1 : s.reg 11#5 = (proofSlot w.req.out e).base

theorem At.prepare_compress (a : w.At b s 342 e) :
    CompressReady w (execute compressArgs s) e ∧
    view (execute compressArgs s) = view s := by
  have h := a.mark
  obtain ⟨p0,p1,pos,mem,stack,live,settings,coeff,work,result,proofs,points,idx⟩ := compressArgs_effect s
  refine ⟨⟨⟨⟨⟨stack.trans h.stack,trivial,settings.trans h.settings,coeff.trans h.coeff,work.trans h.work,result.trans h.result,proofs.trans h.proofs⟩,points.trans h.points⟩,?_,idx.trans h.index⟩,?_,?_⟩,?_⟩
  · rw [pos,h.pc,BitVec.add_assoc];rfl
  · rw [p0,h.points,h.index,point_offset]
  · rw [p1,h.proofs,h.index,proof_offset]
  · unfold view;rw [mem]

end Session

end Crypto.Kzg.Fk20.RISCV64
