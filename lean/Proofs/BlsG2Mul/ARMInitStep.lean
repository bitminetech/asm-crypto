import Proofs.BlsG2Mul.ARMChildSteps

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000

namespace Crypto.BlsG2Mul.ARM64
open Arm64 (State)
open Crypto.Poly1305 (Word)
open Crypto.BlsG2Double (pointRegion)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_outside_delta)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved)
open Crypto.HMACSHA256.ARM64 (writeWords_outside decodedEvents)
open EthLib.Cryptography.Bls (G1 G2)

def InitSite.area : InitSite → Slot | .start => .acc | _ => .selected
def InitSite.after : InitSite → Nat | .start => 172 | .round => 316 | .finish => 524

variable {base : Word} {c : Invocation base} {s : State} {k : InitSite}

theorem InitSite.address (k : InitSite) (a : Active c s) : k.target s = k.area.addr c.cpu := by
  unfold target BlsG1Mul.ARM64.destination
  rw [a.sp]
  cases k <;> simp [area,Slot.addr,dst]

theorem Active.init_ready (a : Active c s) (k : InitSite)
    (pc : s.pc = base+BitVec.ofNat 64 k.pos) : k.Ready base s := by
  have addr := k.address a
  refine ⟨pc,by rw [addr]; exact c.valid _,c.oneValid,?_,?_,?_⟩
  · rw [addr]
    exact c.slot_away k.area c.outOne c.stackOne
  · intro i hi
    exact a.context.readable _ _ (caller_region_read _ _ c.oneValid c.readOne (8 * i) 8 (by change _ ≤ 48; omega))
  · intro i hi
    rw [addr]
    exact a.context.writable _ _ (caller_region_write _ _ (c.valid k.area) (c.slot_write k.area)
      (8 * i) 8 (by change _ ≤ 288; omega))

structure InitStep (c : Invocation base) (k : InitSite) (s : State) : Prop where
  run : LinkedExecution base s (decodedEvents k.code s) (k.done s)
  active : Active c (k.done s)
  pc : (k.done s).pc = base+BitVec.ofNat 64 k.after
  counter : (k.done s).readReg64 .x21 = s.readReg64 .x21
  platform : Platform s (k.done s)
  grants : k.Grants s
  value : Holds (k.done s).mem (k.area.addr c.cpu) G1.zero
  frame : ∀ p, ¬(k.area.region c.cpu).Contains p → (k.done s).mem.cells p = s.mem.cells p

theorem Active.initialize (a : Active c s) (k : InitSite)
    (pc : s.pc = base+BitVec.ofNat 64 k.pos) : InitStep c k s := by
  obtain ⟨g,m⟩ := InitSite.memory (a.init_ready k pc)
  rw [k.address a] at m
  have run := k.replay pc (a.images .wrapper) a.live g
  obtain ⟨sp,live,next,kept⟩ := k.frame s g
  have frame (p : Word) (hp : ¬(k.area.region c.cpu).Contains p) : (k.done s).mem.cells p = s.mem.cells p := by
    rw [m]
    exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ (c.valid k.area) p hp)
  have stable := a.toCurrent.advance run (fun p hit => frame p (fun q => hit (c.slot_exclusive k.area p q)))
  refine ⟨run,⟨stable,sp.trans a.sp,(kept.regs 19#5 (by decide)).trans a.res,
    (kept.regs 20#5 (by decide)).trans a.src,(kept.regs 22#5 (by decide)).trans a.key,
    live.trans a.live,fun p hp => (frame p (fun hit => c.slot_saved k.area p ⟨hit,hp⟩)).trans
      (a.slots p hp)⟩,?_,kept.regs 21#5 (by decide),?_,g,?_,frame⟩
  · rw [next,pc,BitVec.add_assoc]
    cases k <;> rfl
  · exact ⟨fun i hi => kept.regs i (by rw [beq_iff_eq.mp hi]; decide),
      kept.vectors,kept.fpsr,kept.threadPointer⟩
  · rw [m]
    exact initialized_value a.one

#print axioms Active.initialize
end Crypto.BlsG2Mul.ARM64
