import Proofs.KzgFk20.X86LinearTrace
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

open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)

open Crypto.Kzg.BlobToKzgCommitment.X86_64 (arguments)
theorem allocation_trace (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace allocate s = parentTrace allocate t ∧ (parentTrace allocate s).length = 12 := by
  have a := partA_public pc ls lt
  obtain ⟨_,_,u,x⟩ := partA_effect s ls
  obtain ⟨_,_,v,y⟩ := partA_effect t lt
  have b := partB_public (u.trans ((congrArg (· + 36#64) pc).trans v.symm)) x y
  simp only [reserve_and_move,parent_trace_append,List.length_append]
  exact ⟨by rw [a.1,b.1],by rw [a.2,b.2]⟩

theorem linearArgs_public (pc : s.rip = t.rip) (work : s.regs.get .r12 = t.regs.get .r12)
    (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace linearArgs s = parentTrace linearArgs t ∧ (parentTrace linearArgs s).length = 22 := by
  have a := allocation_trace pc ls lt
  obtain ⟨r,_,u,x⟩ := allocate_effect s ls
  obtain ⟨q,_,v,y⟩ := allocate_effect t lt
  obtain ⟨_,_,px,lx⟩ := write_headers _ x
  obtain ⟨_,_,py,ly⟩ := write_headers _ y
  have arg := arguments_public (s := execute capacityOps (execute allocate s))
    (t := execute capacityOps (execute allocate t)) (by rw [px,py,u,v,pc]) lx ly
  have z : headerEvents (execute allocate s) = headerEvents (execute allocate t) := by
    simp [headerEvents,u,v,pc,r,q,allocated,work]
  simp only [linear_split,parent_trace_append,List.length_append,execute_append]
  constructor
  · rw [a.1,capacity_trace _ x,capacity_trace _ y,z,arg.1]
  · rw [a.2,capacity_trace _ x,arg.2];rfl

theorem Ready.write_headers (a : w.Ready b s) (e : Nat) :
    MayWrite (w.auth b) w.req.length.base ∧ MayWrite (w.auth b) (w.req.arena e).base := by
  have v := w.layout.valid
  constructor
  · rintro _ ⟨j,hj,rfl⟩
    exact a.write _ (.inl (.inl (v.length_inside _ (caller_region_contains_offset _ v.length j hj))))
  · rintro _ ⟨j,hj,rfl⟩
    have fit : j < (w.req.arena e).bytes := by
      change j < 8 at hj
      change j < G1Lincomb.required (width e)
      unfold G1Lincomb.required;omega
    exact a.write _ (.inl (.inl (v.arena_inside e _ (caller_region_contains_offset _ (v.arena e) j fit))))

theorem At.linear_allowed (a : w.At b s 57 (e+1)) : Grants (w.auth b) linearArgs s := by
  obtain ⟨r,_,_,x⟩ := allocate_effect s a.mark.live
  obtain ⟨can,more⟩ := a.ready.write_headers e
  have target : (execute allocate s).regs.get .r8 = w.req.work + 548864#64 := by
    simp [r,allocated,a.mark.work]
  simp only [linear_split,grants_append,execute_append]
  refine ⟨⟨?_,capacity_grants x ?_ ?_⟩,arguments_grants⟩
  · rw [reserve_and_move,grants_append];exact ⟨partA_grants,partB_grants⟩
  · rw [target];exact can
  · rw [target,BitVec.add_assoc];exact more

theorem At.linear_path (a : w.At b s 57 (e+1)) (he : e < 63) :
    w.Parent b s (parentTrace linearArgs s) (execute linearArgs s) ∧
    LinearReady w (execute linearArgs s) e ∧
    view (execute linearArgs s) = Fk20.mark w.req e (view s) := by
  obtain ⟨ready,mem⟩ := a.prepare_linear he
  exact ⟨a.ready.path (fragments w.adx).linearArgsOK a.mark.pc a.linear_allowed ready.regs.live,ready,mem⟩

theorem At.linear_public (a : w.At b s 57 (e+1)) (g : w.At b' t 57 (e+1)) :
    parentTrace linearArgs s = parentTrace linearArgs t ∧ (parentTrace linearArgs s).length = 22 := by
  exact linearArgs_public (a.pcEq g) (a.mark.work.trans g.mark.work.symm) a.mark.live g.mark.live

theorem At.roots_path (a : w.At b s 369 e) :
    w.Parent b s (parentTrace (rootsArgs w.adx) s) (execute (rootsArgs w.adx) s) ∧
    RootsReady w (execute (rootsArgs w.adx) s) e ∧
    view (execute (rootsArgs w.adx) s) = view s := by
  obtain ⟨ready,mem⟩ := a.prepare_roots
  exact ⟨a.ready.path (fragments w.adx).rootsArgsOK a.mark.pc (rootsArgs_grants w.adx) ready.regs.live,ready,mem⟩

theorem At.roots_public (a : w.At b s 369 e) (g : w.At b' t 369 e) :
    parentTrace (rootsArgs w.adx) s = parentTrace (rootsArgs w.adx) t ∧ (parentTrace (rootsArgs w.adx) s).length = 3 := by
  exact rootsArgs_public w.adx (a.pcEq g) (a.spEq g) a.mark.live g.mark.live

theorem At.fft_path (a : w.At b s 392 e) :
    w.Parent b s (parentTrace (fftArgs w.adx) s) (execute (fftArgs w.adx) s) ∧
    FftReady w (execute (fftArgs w.adx) s) e ∧
    view (execute (fftArgs w.adx) s) = view s := by
  obtain ⟨ready,mem⟩ := a.prepare_fft
  exact ⟨a.ready.path (fragments w.adx).fftArgsOK a.mark.pc (fftArgs_grants w.adx) ready.regs.live,ready,mem⟩

theorem At.fft_public (a : w.At b s 392 e) (g : w.At b' t 392 e) :
    parentTrace (fftArgs w.adx) s = parentTrace (fftArgs w.adx) t ∧ (parentTrace (fftArgs w.adx) s).length = 3 := by
  exact fftArgs_public w.adx (a.pcEq g) (a.spEq g) a.mark.live g.mark.live

theorem At.reversal_path (a : w.At b s 420 e) :
    w.Parent b s (parentTrace (reversalArgs w.adx) s) (execute (reversalArgs w.adx) s) ∧
    ReversalReady w (execute (reversalArgs w.adx) s) e ∧
    view (execute (reversalArgs w.adx) s) = view s := by
  obtain ⟨ready,mem⟩ := a.prepare_reversal
  exact ⟨a.ready.path (fragments w.adx).reversalArgsOK a.mark.pc (reversalArgs_grants w.adx) ready.regs.live,ready,mem⟩

theorem At.reversal_public (a : w.At b s 420 e) (g : w.At b' t 420 e) :
    parentTrace (reversalArgs w.adx) s = parentTrace (reversalArgs w.adx) t ∧ (parentTrace (reversalArgs w.adx) s).length = 3 := by
  exact reversalArgs_public w.adx (a.pcEq g) (a.spEq g) a.mark.live g.mark.live

theorem At.compress_path (a : w.At b s 450 e) :
    w.Parent b s (parentTrace compressArgs s) (execute compressArgs s) ∧
    CompressReady w (execute compressArgs s) e ∧
    view (execute compressArgs s) = view s := by
  obtain ⟨ready,mem⟩ := a.prepare_compress
  exact ⟨a.ready.path (fragments w.adx).compressArgsOK a.mark.pc (compressArgs_grants) ready.regs.live,ready,mem⟩

theorem At.compress_public (a : w.At b s 450 e) (g : w.At b' t 450 e) :
    parentTrace compressArgs s = parentTrace compressArgs t ∧ (parentTrace compressArgs s).length = 4 := by
  exact compressArgs_public (a.pcEq g) (a.spEq g) a.mark.live g.mark.live

end Session

end Crypto.Kzg.Fk20.X86_64
