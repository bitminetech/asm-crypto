import Proofs.Secp256k1Verify.Answer
import Proofs.Secp256k1Verify.RISCVReturnReplay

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
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Sign (bit64)

structure Completed (value : Option Bool) (s u t : CPU) : Prop where
  status : t.reg 10 = Verify.status value
  pc : t.pc = s.reg 1
  stack : t.reg 2#5 = s.reg 2#5
  saved : ∀ i : Fin 13, t.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  memory : t.mem = answer u.mem (s.reg 13) value

def finish : Option Bool → List Op
  | none => restoreCode
  | some _ => publish ++ restoreCode

def Ready (base : BitVec 64) (s u : CPU) : Option Bool → Prop
  | none => ReturnFrame base s u ∧ u.pc = base + 1812#64 ∧ u.reg 10 = 5
  | some b => StoreReady base s u ∧ u.reg 21 = bit64 b

variable {base s u value}

attribute [local irreducible] runOps observations

theorem Ready.run (h : Ready base s u value) :
    Replay (program base) u (observations (finish value) u) (runOps (finish value) u) ∧
    Completed value s u (runOps (finish value) u) := by
  cases value with
  | none =>
    obtain ⟨f,atEnd,invalid⟩ := h
    have z := f.restored
    exact ⟨f.replay atEnd, z.status.trans invalid,z.pc,z.stack,z.saved,z.memory⟩
  | some b =>
    obtain ⟨f,flag⟩ := h
    have w := f.done
    have z := f.after.restored
    have q : (runOps publish u).pc = base + 1812#64 := by rw [w.pc,f.pc,BitVec.add_assoc]; rfl
    rw [finish,observations_append,run_append]
    refine ⟨f.replay.append (f.after.replay q),z.status.trans w.status,z.pc,z.stack,z.saved,?_⟩
    rw [z.memory,w.memory,f.out,flag]
    rfl

theorem ReturnFrame.public {t v} (f : ReturnFrame base s u)
    (g : ReturnFrame base t v) (pc : u.pc = v.pc) (sp : s.reg 2 = t.reg 2) :
    observations restoreCode u = observations restoreCode v := by
  exact restore_public pc (by rw [f.stack,g.stack,sp])

theorem Ready.public {t v} (h : Ready base s u value)
    (g : Ready base t v value) (sp : s.reg 2 = t.reg 2)
    (out : s.reg 13 = t.reg 13) :
    observations (finish value) u = observations (finish value) v := by
  cases value with
  | none =>
    obtain ⟨p,c,_⟩ := h
    obtain ⟨q,d,_⟩ := g
    exact p.public q (c.trans d.symm) sp
  | some b =>
    obtain ⟨p,_⟩ := h
    obtain ⟨q,_⟩ := g
    have front := publish_public (p.pc.trans q.pc.symm) (by rw [p.out,q.out,out])
    have back := p.after.public q.after (by rw [p.done.pc,q.done.pc,p.pc,q.pc]) sp
    rw [finish,observations_append,observations_append,front,back]

theorem finish_cost (v : Option Bool) (s : CPU) : (observations (finish v) s).length ≤ 17 := by
  rw [PointMul.RISCV64.observations_length]
  cases v <;> simp only [finish] <;> decide +kernel

end Crypto.Secp256k1.Verify.RISCV64
