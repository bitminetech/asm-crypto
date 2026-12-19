import Proofs.Secp256k1Verify.RISCVLaunch
import Proofs.Secp256k1Verify.Stable
import Proofs.Secp256k1Decompress.PointView
import Proofs.Secp256k1LiftX.RISCVNative

namespace Crypto.Secp256k1.Verify.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Crypto.RISCV64 (Access Addr Reg)
open Crypto.RISCV64.Linked (Replay fragment_replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (Op scalar DataGrants observations observations_append dataGrants_append)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Sign.RISCV64 (run_append)
open Crypto.Baseline (Region)
open Decompress (input_equal)

def keyBuffer (s : CPU) : Region := ⟨s.reg 10,33⟩
def initialKey (s : CPU) := LiftX.bytesAt s.mem (keyBuffer s).base
def localSP (s : CPU) := s.reg 2 - 944#64

structure DecodeStart (base : BitVec 64) (s : CPU) : Prop extends Launch base s where
  space : Space (localSP s) 992
  valid : (keyBuffer s).Valid
  apart : (frame s).Disjoint (keyBuffer s)
  clear : (work (localSP s) 992).Disjoint (keyBuffer s)
  child : LiftX.RISCV64.Invocation (liftBase base) (liftStart s)

attribute [local irreducible] liftStart framed pointed initialKey
variable {base s}

theorem Launch.input (h : Launch base s) : LiftX.RISCV64.inputBuffer (liftStart s) = keyBuffer s :=
  congrArg (fun p => (⟨p,33⟩ : Region)) ((h.called.saved 10 (by decide)).trans (pointed_effect h.initial).input)

theorem Launch.output (h : Launch base s) :
    LiftX.RISCV64.outputBuffer (liftStart s) = slotAt (localSP s) 0 96 := by
  have addr := (h.called.saved 11 (by decide)).trans (pointed_effect h.initial).dest
  simp only [LiftX.RISCV64.outputBuffer,slotAt,localSP,BitVec.add_zero]
  exact congrArg (fun p => (⟨p,96⟩ : Region)) addr

theorem Launch.sp (h : Launch base s) : (liftStart s).reg 2 = localSP s := by
  exact (h.called.saved 2 (by decide)).trans (pointed_effect h.initial).stack

theorem DecodeStart.unchanged (h : DecodeStart base s) :
    Stable (framed s).mem (liftStart s).mem (localSP s) 992 := by
  rw [h.called.memory,(pointed_effect h.initial).memory]
  exact Stable.refl _ _ _

theorem DecodeStart.key (h : DecodeStart base s) :
    LiftX.RISCV64.inputBytes (liftStart s) = initialKey s := by
  unfold LiftX.RISCV64.inputBytes initialKey
  rw [h.input]
  apply input_equal h.valid rfl
  intro p hp
  refine (h.unchanged p (fun hit => h.clear p ⟨hit,hp⟩)).trans ?_
  exact framed_outside h.initial p (fun hit => h.apart p ⟨hit,hp⟩)

theorem DecodeStart.public {t} (h : DecodeStart base s) (g : DecodeStart base t)
    (stack : s.reg 2 = t.reg 2) (input : s.reg 10 = t.reg 10)
    (same : initialKey s = initialKey t) : LiftX.RISCV64.SamePublic (liftStart s) (liftStart t) := by
  have sp : localSP s = localSP t := by rw [localSP,localSP,stack]
  refine ⟨?_,?_,?_,h.key.trans (same.trans g.key.symm),h.called.link.trans g.called.link.symm⟩
  · rw [h.sp,g.sp,sp]
  · rw [h.input,g.input]; exact input
  · rw [h.output,g.output,sp]

end Crypto.Secp256k1.Verify.RISCV64
