import Proofs.P256Verify.KeyBytes
import Proofs.P256Verify.X86Loader
import Proofs.P256Verify.X86Launch
import Proofs.P256Verify.Stable
import Proofs.P256ECDH.X86Equal
import Proofs.P256PointLoad.X86Equal

namespace Crypto.P256.Verify.X86_64
open X86
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.Baseline (Authority)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open ECDH.X86_64 (parentTrace observes DataGrants trace_append data_grants_append)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (DataPermitted execute_append)
open Crypto.Baseline (Region)


def keyBuffer (s : Cpu) : Region := ⟨s.regs.get .rdi,65⟩
def initialKey (s : Cpu) := PointLoad.bytesAt (byteView s.mem) (keyBuffer s).base
def localSP (s : Cpu) := s.regs.get .rsp - 888#64

structure DecodeStart (base : BitVec 64) (a : Authority) (s : Cpu) : Prop extends Launch base a s where
  space : Space (localSP s) 920
  valid : (keyBuffer s).Valid
  apart : (frame s).Disjoint (keyBuffer s)
  clear : (work (localSP s) 920).Disjoint (keyBuffer s)
  child : ∃ c : PointLoad.X86_64.Resources (liftBase base), c.cpu = liftStart s ∧ c.authority = a

attribute [local irreducible] liftStart framed pointed initialKey
variable {base a s}

theorem Launch.input (h : Launch base a s) : PointLoad.X86_64.inputAt (liftStart s) = keyBuffer s :=
  congrArg (fun p => (⟨p,65⟩ : Region)) ((h.called.saved .rdi (by decide)).trans (pointed_effect h.initial).input)

theorem Launch.output (h : Launch base a s) :
    PointLoad.X86_64.outputAt (liftStart s) = slotAt (localSP s) 0 96 := by
  have addr := (h.called.saved .rsi (by decide)).trans (pointed_effect h.initial).dest
  simp only [PointLoad.X86_64.outputAt,slotAt,localSP,BitVec.add_zero]
  exact congrArg (fun p => (⟨p,96⟩ : Region)) addr

theorem Launch.sp (h : Launch base a s) : (liftStart s).regs.get .rsp = localSP s - 8#64 := by
  rw [h.called.stack,(pointed_effect h.initial).stack]; rfl

theorem DecodeStart.unchanged (h : DecodeStart base a s) :
    Stable (byteView (framed s).mem) (byteView (liftStart s).mem) (localSP s) 920 := by
  rw [h.called.memory,(pointed_effect h.initial).memory,byteView_write64,(pointed_effect h.initial).stack]
  exact Stable.push h.space (by decide) _

theorem DecodeStart.key (h : DecodeStart base a s) :
    PointLoad.bytesAt (byteView (liftStart s).mem) (PointLoad.X86_64.inputAt (liftStart s)).base = initialKey s := by
  unfold initialKey
  rw [h.input]
  apply input_equal h.valid rfl
  intro p hp
  refine (h.unchanged p (fun hit => h.clear p ⟨hit,hp⟩)).trans ?_
  simp only [byteView,Arm64.Memory.ofFn,framed_outside h.initial p (fun hit => h.apart p ⟨hit,hp⟩)]

end Crypto.P256.Verify.X86_64
