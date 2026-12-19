import Proofs.Secp256k1Verify.Answer
import Proofs.Secp256k1Verify.ARMReturnReplay

namespace Crypto.Secp256k1.Verify.ARM64
open Arm64 (State)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open ECDH.ARM64 (run_append)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Sign (bit64)

structure Completed (value : Option Bool) (s u t : State) : Prop where
  status : t.readReg64 .x0 = Verify.status value
  pc : t.pc = s.readReg64 .lr
  stack : t.sp = s.sp
  saved : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  memory : t.mem = answer u.mem (s.readReg64 .x3) value
  live : t.status = .Running
  platform : t.readReg64 .x18 = s.readReg64 .x18

def finish : Option Bool → List Instr
  | none => closing
  | some _ => publish ++ closing

def Ready (base : BitVec 64) (s u : State) : Option Bool → Prop
  | none => ReturnFrame base s u ∧ u.pc = base + 768#64 ∧ u.readReg64 .x0 = 5
  | some b => StoreReady base s u ∧ u.readReg64 .x23 = bit64 b

variable {base s u value}

attribute [local irreducible] runDecoded decodedEvents

theorem Ready.run (h : Ready base s u value) :
    LinkedExecution (program base) u (decodedEvents (finish value) u) (runDecoded (finish value) u) ∧
    Completed value s u (runDecoded (finish value) u) := by
  cases value with
  | none =>
    obtain ⟨f,atEnd,invalid⟩ := h
    have z := f.restored
    exact ⟨f.replay atEnd, z.status.trans invalid,z.pc,z.stack,z.saved,z.memory,z.live,z.platform.trans f.platform⟩
  | some b =>
    obtain ⟨f,flag⟩ := h
    have w := f.done
    have z := f.after.restored
    have q : (runDecoded publish u).pc = base + 768#64 := by rw [w.pc,f.pc,BitVec.add_assoc]; rfl
    rw [finish,decodedEvents_append,run_append]
    refine ⟨f.replay.append (f.after.replay q),z.status.trans w.status,z.pc,z.stack,z.saved,?_,z.live,z.platform.trans f.after.platform⟩
    rw [z.memory,w.memory,f.out,flag]
    rfl

theorem ReturnFrame.public {t v} (f : ReturnFrame base s u)
    (g : ReturnFrame base t v) (pc : u.pc = v.pc) (sp : s.sp = t.sp)
    (lr : s.readReg64 .lr = t.readReg64 .lr) :
    decodedEvents closing u = decodedEvents closing v := by
  rw [closing,caller_return_events f.initial f.kept f.stack f.restored.pc,
    caller_return_events g.initial g.kept g.stack g.restored.pc,pc,f.stack,g.stack,sp,lr]

theorem Ready.public {t v} (h : Ready base s u value)
    (g : Ready base t v value) (sp : s.sp = t.sp)
    (out : s.readReg64 .x3 = t.readReg64 .x3) (lr : s.readReg64 .lr = t.readReg64 .lr) :
    decodedEvents (finish value) u = decodedEvents (finish value) v := by
  cases value with
  | none =>
    obtain ⟨p,c,_⟩ := h
    obtain ⟨q,d,_⟩ := g
    exact p.public q (c.trans d.symm) sp lr
  | some b =>
    obtain ⟨p,_⟩ := h
    obtain ⟨q,_⟩ := g
    have front := publish_public (p.pc.trans q.pc.symm) (by rw [p.out,q.out,out])
      (by rw [p.stack,q.stack,sp]) p.write q.write
    have back := p.after.public q.after (by rw [p.done.pc,q.done.pc,p.pc,q.pc]) sp lr
    rw [finish,decodedEvents_append,decodedEvents_append,front,back]

theorem finish_cost (v : Option Bool) (s : State) : (decodedEvents (finish v) s).length ≤ 17 := by
  rw [Crypto.HMACSHA256.ARM64.decodedEvents_length]
  cases v <;> simp only [finish] <;> decide +kernel

end Crypto.Secp256k1.Verify.ARM64
