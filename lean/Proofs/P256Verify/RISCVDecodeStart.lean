import Proofs.P256Verify.KeyBytes
import Proofs.P256Verify.RISCVLoader
import Proofs.P256Verify.RISCVLaunch
import Proofs.P256Verify.Stable
import Proofs.P256ECDH.RISCVEqual
import Proofs.P256PointLoad.RISCVEqual

namespace Crypto.P256.Verify.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Crypto.RISCV64 (Access Addr Reg)
open Crypto.RISCV64.Linked (Replay fragment_replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (Op scalar DataGrants observations observations_append dataGrants_append)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Sign.RISCV64 (run_append)
open Crypto.Baseline (Region)


def keyBuffer (s : CPU) : Region := ⟨s.reg 10,65⟩
def initialKey (s : CPU) := PointLoad.bytesAt s.mem (keyBuffer s).base
def localSP (s : CPU) := s.reg 2 - 944#64

structure DecodeStart (base : BitVec 64) (s : CPU) : Prop extends Launch base s where
  space : Space (localSP s) 992
  valid : (keyBuffer s).Valid
  apart : (frame s).Disjoint (keyBuffer s)
  clear : (work (localSP s) 992).Disjoint (keyBuffer s)
  child : ∃ c : PointLoad.RISCV64.Resources (liftBase base), c.cpu = liftStart s

attribute [local irreducible] liftStart framed pointed initialKey
variable {base s}

theorem Launch.input (h : Launch base s) : PointLoad.RISCV64.inputAt (liftStart s) = keyBuffer s :=
  congrArg (fun p => (⟨p,65⟩ : Region)) ((h.called.saved 10 (by decide)).trans (pointed_effect h.initial).input)

theorem Launch.output (h : Launch base s) :
    PointLoad.RISCV64.outputAt (liftStart s) = slotAt (localSP s) 0 96 := by
  have addr := (h.called.saved 11 (by decide)).trans (pointed_effect h.initial).dest
  simp only [PointLoad.RISCV64.outputAt,slotAt,localSP,BitVec.add_zero]
  exact congrArg (fun p => (⟨p,96⟩ : Region)) addr

theorem Launch.sp (h : Launch base s) : (liftStart s).reg 2 = localSP s := by
  exact (h.called.saved 2 (by decide)).trans (pointed_effect h.initial).stack

theorem DecodeStart.unchanged (h : DecodeStart base s) :
    Stable (framed s).mem (liftStart s).mem (localSP s) 992 := by
  rw [h.called.memory,(pointed_effect h.initial).memory]
  exact Stable.refl _ _ _

theorem DecodeStart.key (h : DecodeStart base s) :
    PointLoad.bytesAt (liftStart s).mem (PointLoad.RISCV64.inputAt (liftStart s)).base = initialKey s := by
  unfold initialKey
  rw [h.input]
  apply input_equal h.valid rfl
  intro p hp
  refine (h.unchanged p (fun hit => h.clear p ⟨hit,hp⟩)).trans ?_
  exact framed_outside h.initial p (fun hit => h.apart p ⟨hit,hp⟩)

end Crypto.P256.Verify.RISCV64
