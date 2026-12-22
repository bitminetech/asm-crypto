import Proofs.Secp256k1Verify.X86Launch
import Proofs.Secp256k1Verify.Stable
import Proofs.Secp256k1Decompress.PointView
import Proofs.Secp256k1LiftX.X86Native

namespace Crypto.Secp256k1.Verify.X86_64
open X86
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.Baseline (Authority)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open ECDH.X86_64 (parentTrace observes DataGrants trace_append data_grants_append)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (DataPermitted execute_append)
open Crypto.Baseline (Region)
open Decompress (input_equal)

def keyBuffer (s : Cpu) : Region := ⟨s.regs.get .rdi,33⟩
def initialKey (s : Cpu) := LiftX.bytesAt (byteView s.mem) (keyBuffer s).base
def localSP (s : Cpu) := s.regs.get .rsp - 888#64

structure DecodeStart (base : BitVec 64) (a : Authority) (s : Cpu) : Prop extends Launch base a s where
  space : Space (localSP s) 920
  valid : (keyBuffer s).Valid
  apart : (frame s).Disjoint (keyBuffer s)
  clear : (work (localSP s) 920).Disjoint (keyBuffer s)
  child : LiftX.X86_64.Invocation (liftBase base) a (liftStart s)

attribute [local irreducible] liftStart framed pointed initialKey
variable {base a s}

theorem Launch.input (h : Launch base a s) : LiftX.X86_64.inputBuffer (liftStart s) = keyBuffer s :=
  congrArg (fun p => (⟨p,33⟩ : Region)) ((h.called.saved .rdi (by decide)).trans (pointed_effect h.initial).input)

theorem Launch.output (h : Launch base a s) :
    LiftX.X86_64.outputBuffer (liftStart s) = slotAt (localSP s) 0 96 := by
  have addr := (h.called.saved .rsi (by decide)).trans (pointed_effect h.initial).dest
  simp only [LiftX.X86_64.outputBuffer,slotAt,localSP,BitVec.add_zero]
  exact congrArg (fun p => (⟨p,96⟩ : Region)) addr

theorem Launch.sp (h : Launch base a s) : (liftStart s).regs.get .rsp = localSP s - 8#64 := by
  rw [h.called.stack,(pointed_effect h.initial).stack]; rfl

theorem DecodeStart.unchanged (h : DecodeStart base a s) :
    Stable (byteView (framed s).mem) (byteView (liftStart s).mem) (localSP s) 920 := by
  rw [h.called.memory,(pointed_effect h.initial).memory,byteView_write64,(pointed_effect h.initial).stack]
  exact Stable.push h.space (by decide) _

theorem DecodeStart.key (h : DecodeStart base a s) :
    LiftX.X86_64.inputBytes (liftStart s) = initialKey s := by
  unfold LiftX.X86_64.inputBytes initialKey
  rw [h.input]
  apply input_equal h.valid rfl
  intro p hp
  refine (h.unchanged p (fun hit => h.clear p ⟨hit,hp⟩)).trans ?_
  simp only [byteView,Arm64.Memory.ofFn,framed_outside h.initial p (fun hit => h.apart p ⟨hit,hp⟩)]

theorem DecodeStart.public {b t} (h : DecodeStart base a s) (g : DecodeStart base b t)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (input : s.regs.get .rdi = t.regs.get .rdi)
    (same : initialKey s = initialKey t) : LiftX.X86_64.SamePublic (liftStart s) (liftStart t) := by
  have sp : localSP s = localSP t := by rw [localSP,localSP,stack]
  refine ⟨?_,?_,?_,h.key.trans (same.trans g.key.symm),h.called.link.trans g.called.link.symm⟩
  · rw [h.sp,g.sp,sp]
  · rw [h.input,g.input]; exact input
  · rw [h.output,g.output,sp]

end Crypto.Secp256k1.Verify.X86_64
