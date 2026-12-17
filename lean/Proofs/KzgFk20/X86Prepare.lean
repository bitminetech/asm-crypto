import Proofs.KzgFk20.X86LinearArgs
import Proofs.KzgFk20.X86Fill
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
open Crypto.Kzg.G1Fft (pointSlot)
open Crypto.ARM64.Imported (caller_region_write)
abbrev order (w : Session) := w.base + BitVec.ofInt 64 (orderDelta w.adx)
abbrev count (w : Session) := w.base + BitVec.ofInt 64 (countDelta w.adx)
abbrev stride (w : Session) := w.base + BitVec.ofInt 64 (strideDelta w.adx)

structure LinearReady (w : Session) (s : Cpu) (e : Nat) : Prop where
  regs : Iteration w.req w.frame w.base 155 (e+1) s
  arg0 : s.regs.get .rdi = (w.req.combination e).points
  arg1 : s.regs.get .rsi = (w.req.combination e).scalars
  arg2 : s.regs.get .rdx = (w.req.combination e).count
  arg3 : s.regs.get .rcx = (w.req.combination e).work
  arg4 : s.regs.get .r8 = (w.req.combination e).result

theorem At.prepare_linear (a : w.At b s 57 (e+1)) (he : e < 63) :
    LinearReady w (execute linearArgs s) e ∧
    view (execute linearArgs s) = Fk20.mark w.req e (view s) := by
  have h := a.mark
  obtain ⟨p0,p1,p2,p3,p4,pos,mem,stack,live,settings,coeff,work,result,proofs,idx⟩ := linearArgs_effect s h.live
  refine ⟨⟨⟨⟨⟨stack.trans h.stack,live,settings.trans h.settings,coeff.trans h.coeff,work.trans h.work,result.trans h.result,proofs.trans h.proofs⟩,trivial⟩,?_,idx.trans h.index⟩,?_,?_,?_,?_,?_⟩,?_⟩
  · rw [pos,h.pc,BitVec.add_assoc];rfl
  · rw [p0,h.settings];rfl
  · rw [p1,h.coeff,h.index,shift_offset,BitVec.add_comm];rfl
  · rw [p2,h.work];rfl
  · rw [p3,h.work];rfl
  · rw [p4,h.work,h.index,word_prev,point_next];rfl
  · unfold view;rw [mem,byteView_write64,byteView_write64,h.work,h.index,shift_width he,BitVec.add_comm _ 37160#64,shift_size];rfl

structure RootsReady (w : Session) (s : Cpu) (e : Nat) : Prop where
  regs : Iteration w.req w.frame w.base 387 e s
  arg0 : s.regs.get .rdi = w.order
  arg1 : s.regs.get .rsi = w.req.roots.base

theorem At.prepare_roots (a : w.At b s 369 e) :
    RootsReady w (execute (rootsArgs w.adx) s) e ∧
    view (execute (rootsArgs w.adx) s) = view s := by
  have h := a.mark
  obtain ⟨p0,p1,pos,mem,stack,live,settings,coeff,work,result,proofs,idx⟩ := rootsArgs_effect w.adx s h.live
  refine ⟨⟨⟨⟨⟨stack.trans h.stack,live,settings.trans h.settings,coeff.trans h.coeff,work.trans h.work,result.trans h.result,proofs.trans h.proofs⟩,trivial⟩,?_,idx.trans h.index⟩,?_,?_⟩,?_⟩
  · rw [pos,h.pc,BitVec.add_assoc];rfl
  · rw [p0,h.pc,BitVec.add_assoc];unfold order;cases w.adx <;> rfl
  · rw [p1,h.work];rfl
  · unfold view;rw [mem]

structure FftReady (w : Session) (s : Cpu) (e : Nat) : Prop where
  regs : Iteration w.req w.frame w.base 415 e s
  arg0 : s.regs.get .rdi = w.req.points.base
  arg1 : s.regs.get .rsi = w.count
  arg2 : s.regs.get .rdx = w.req.roots.base

theorem At.prepare_fft (a : w.At b s 392 e) :
    FftReady w (execute (fftArgs w.adx) s) e ∧
    view (execute (fftArgs w.adx) s) = view s := by
  have h := a.mark
  obtain ⟨p0,p1,p2,pos,mem,stack,live,settings,coeff,work,result,proofs,idx⟩ := fftArgs_effect w.adx s h.live
  refine ⟨⟨⟨⟨⟨stack.trans h.stack,live,settings.trans h.settings,coeff.trans h.coeff,work.trans h.work,result.trans h.result,proofs.trans h.proofs⟩,trivial⟩,?_,idx.trans h.index⟩,?_,?_,?_⟩,?_⟩
  · rw [pos,h.pc,BitVec.add_assoc];rfl
  · rw [p0,h.work];rfl
  · rw [p1,h.pc,BitVec.add_assoc];unfold count;cases w.adx <;> rfl
  · rw [p2,h.work];rfl
  · unfold view;rw [mem]

structure ReversalReady (w : Session) (s : Cpu) (e : Nat) : Prop where
  regs : Iteration w.req w.frame w.base 442 e s
  arg0 : s.regs.get .rdi = w.req.points.base
  arg1 : s.regs.get .rsi = w.count
  arg2 : s.regs.get .rdx = w.stride

theorem At.prepare_reversal (a : w.At b s 420 e) :
    ReversalReady w (execute (reversalArgs w.adx) s) e ∧
    view (execute (reversalArgs w.adx) s) = view s := by
  have h := a.mark
  obtain ⟨p0,p1,p2,pos,mem,stack,live,settings,coeff,work,result,proofs,idx⟩ := reversalArgs_effect w.adx s h.live
  refine ⟨⟨⟨⟨⟨stack.trans h.stack,live,settings.trans h.settings,coeff.trans h.coeff,work.trans h.work,result.trans h.result,proofs.trans h.proofs⟩,trivial⟩,?_,idx.trans h.index⟩,?_,?_,?_⟩,?_⟩
  · rw [pos,h.pc,BitVec.add_assoc];rfl
  · rw [p0,h.work];rfl
  · rw [p1,h.pc,BitVec.add_assoc];unfold count;cases w.adx <;> rfl
  · rw [p2,h.pc,BitVec.add_assoc];unfold stride;cases w.adx <;> rfl
  · unfold view;rw [mem]

structure CompressReady (w : Session) (s : Cpu) (e : Nat) : Prop where
  regs : Iteration w.req w.frame w.base 472 e s
  arg0 : s.regs.get .rdi = (pointSlot w.req.points e).base
  arg1 : s.regs.get .rsi = (proofSlot w.req.out e).base

theorem At.prepare_compress (a : w.At b s 450 e) :
    CompressReady w (execute compressArgs s) e ∧
    view (execute compressArgs s) = view s := by
  have h := a.mark
  obtain ⟨p0,p1,pos,mem,stack,live,settings,coeff,work,result,proofs,idx⟩ := compressArgs_effect s h.live
  refine ⟨⟨⟨⟨⟨stack.trans h.stack,live,settings.trans h.settings,coeff.trans h.coeff,work.trans h.work,result.trans h.result,proofs.trans h.proofs⟩,trivial⟩,?_,idx.trans h.index⟩,?_,?_⟩,?_⟩
  · rw [pos,h.pc,BitVec.add_assoc];rfl
  · rw [p0,h.work,h.index,point_next]
  · rw [p1,h.proofs,h.index,proof_offset]
  · unfold view;rw [mem]

end Session

end Crypto.Kzg.Fk20.X86_64
