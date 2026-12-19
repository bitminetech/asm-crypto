import Proofs.Secp256k1Verify.RISCVLiftArgs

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

def liftBase (base : BitVec 64) := base + destination (operation 0)
def liftStart (s : CPU) := enter 0 (pointed s)
def entrance (s : CPU) :=
  (observations saveCode s ++ observations pointers (framed s)) ++ observations [transfer 0] (pointed s)

structure Launch (base : BitVec 64) (s : CPU) : Prop where
  initial : Initial base s
  image : Loaded (program base) s.mem
  exec : CodeGrants VerifyImage.RISCV64.instructions base s
  aligned : (frame s).base.toNat % 8 = 0

attribute [local irreducible] runOps observations framed enter
variable {base s}

theorem Launch.called (h : Launch base s) : Entered 0 base (pointed s) (liftStart s) :=
  transfer_effect 0 (pointed_effect h.initial).pc

theorem Launch.replay (h : Launch base s) : Replay (program base) s (entrance s) (liftStart s) := by
  have front := opening_replay h.initial h.image h.exec h.aligned
  have p := pointed_effect h.initial
  have pc : (framed s).pc = base + 56#64 := by
    unfold framed; rw [(save_effect s).2.1,h.initial.pc]
  have mid : Replay (program base) (framed s) (observations pointers (framed s)) (pointed s) := by
    refine fragment_replay (pointers_checked base) pc (front.keeps_code h.image)
      (front.keeps_exec (r := ()) h.exec) ?_
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  have start := front.append mid
  apply start.append
  exact transfer_replay 0 p.pc (start.keeps_code h.image) (start.keeps_exec (r := ()) h.exec)

theorem Launch.public {t} (h : Launch base s) (g : Launch base t)
    (stack : s.reg 2 = t.reg 2) : entrance s = entrance t := by
  have p := pointed_effect h.initial
  have q := pointed_effect g.initial
  have pc := h.initial.pc.trans g.initial.pc.symm
  have one := save_public pc stack
  have two := pointers_public (s := framed s) (t := framed t)
    (by unfold framed; rw [(save_effect s).2.1,(save_effect t).2.1,pc])
  have three := transfer_public 0 (p.pc.trans q.pc.symm)
  rw [entrance,entrance,one,two,three]

theorem entrance_cost (s : CPU) : 0 < (entrance s).length ∧ (entrance s).length ≤ 24 := by
  simp only [entrance,List.length_append,PointMul.RISCV64.observations_length]
  decide +kernel

end Crypto.Secp256k1.Verify.RISCV64
