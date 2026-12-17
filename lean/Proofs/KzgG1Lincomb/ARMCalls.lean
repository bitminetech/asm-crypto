import Proofs.KzgG1Lincomb.Push
import Proofs.KzgG1Lincomb.Buffers
import Proofs.KzgG1Lincomb.ARMAdvance

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.ARM64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.G1Fft (Frame)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {s t : State} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}


open Crypto.Kzg.G1Fft (wordAt Copied HasPoint same_point)
open Crypto.Kzg.BatchInverse (Outside slot)
open Crypto.ARM64.Imported (read8_of_cell caller_region_contains_offset)
open EthLib.Cryptography.Bls (G1)

open Arm64 Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)

def entered (c : Site) (u : State) := execute (callAt (site c) (delta c)) u

theorem call_transfer (base : Address) (c : Site) (u : State)
    (pc : u.pc = base + BitVec.ofNat 64 (site c)) :
    let t := entered c u
    t.pc = receiver base c ∧ t.readReg64 .lr = link base c ∧ t.sp = u.sp ∧ t.mem = u.mem ∧
    t.status = u.status ∧ ∀ i : BitVec 5, i ≠ 30#5 → t.regs.regs i = u.regs.regs i := by
  have target : u.pc + BitVec.ofInt 64 (delta c - site c) = receiver base c := by
    rw [pc,BitVec.add_assoc,← BitVec.ofInt_natCast,← BitVec.ofInt_add,← add_sub_assoc,add_sub_cancel_left]
    rfl
  simp only [entered,callAt,Crypto.Poly1305.ARM64.call_state,target,link]
  refine ⟨rfl,?_,rfl,rfl,rfl,?_⟩
  · simp [State.setPC,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,pc,
      BitVec.add_assoc,BitVec.ofNat_add]
  · intro i ne
    simp [State.setPC,State.writeReg64,RegFile.write,ne]

namespace Session
variable {w : Session} {b : Bool} {op : Site}

theorem jump_ok (op : Site) :
    Crypto.Poly1305.ARM64.decodeAt wrapper (site op) = some (callAt (site op) (delta op)) := by
  cases op
  · exact fragments.canonicalCallOK
  · exact fragments.bucketCallOK
  · exact fragments.runningCallOK
  · exact fragments.partialCallOK
  · exact fragments.totalCallOK
  · exact fragments.twiceCallOK

structure Permission (w : Session) : Prop where
  room : 8 ≤ w.frame.child

def jumpTrace (w : Session) (op : Site) (s : State) : Events := [instructionObservation (callAt (site op) (delta op)) s]

theorem jump_public (h : w.Here b s (site op)) {b' : Bool} (k : w.Here b' t (site op)) :
    w.jumpTrace op s = w.jumpTrace op t := by
  simp [jumpTrace,instructionObservation,callAt,execInstWithSvc,State.setPC,State.writeReg64,dataAccesses,h.pc,k.pc,h.stack,k.stack]

theorem Here.jump_path (h : w.Here b s (site op)) (g : w.Permission) :
    w.Parent b s (w.jumpTrace op s) (entered op s) := by
  exact jump (jump_ok op) (.call _) h.pc (by cases op <;> decide)
    h.active.ready.code h.live ((call_transfer w.base op s h.pc).2.2.2.2.1.trans h.live)

structure Launch (w : Session) (b : Bool) (op : Site) (c : Cursor) (s u : State) : Prop where
  incoming : w.Incoming b op c u
  store : Outside w.frame.callee (view s) (view u)
  stack : u.sp = s.sp
  result : u.readReg64 .x19 = s.readReg64 .x19
  points : u.readReg64 .x20 = s.readReg64 .x20
  count : u.readReg64 .x21 = s.readReg64 .x21
  buf : u.readReg64 .x22 = s.readReg64 .x22
  temp : u.readReg64 .x23 = s.readReg64 .x23
  cursor : u.readReg64 .x24 = s.readReg64 .x24
  win : u.readReg64 .x25 = s.readReg64 .x25
  ptr : u.readReg64 .x26 = s.readReg64 .x26
  saved : u.readReg64 .x27 = s.readReg64 .x27

theorem Here.launch (h : w.Here b s (site op)) (g : w.Permission)
    (hc : c.Valid w.req.n op) (par : Params w.req w.frame c op s)
    (input : ChildInputs w.req w.frame c (view s) op) :
    Launch w b op c s (entered op s) := by
  have path := h.jump_path g
  obtain ⟨pc,ret,sp,m,alive,regs⟩ := call_transfer w.base op s h.pc
  have active := h.active.same path m
  have store : Outside w.frame.callee (view s) (view (entered op s)) := by
    intro p hp;unfold view;rw [m]
  exact ⟨⟨active,hc,pc,sp.trans h.stack,ret,alive.trans h.live,
    ⟨(regs 0#5 (by decide)).trans par.1,(regs 1#5 (by decide)).trans par.2.1,
      fun ok => (regs 2#5 (by decide)).trans (par.2.2 ok)⟩,
    (pass w.layout hc store).1 input⟩,store,sp,
    regs 19#5 (by decide),
    regs 20#5 (by decide),
    regs 21#5 (by decide),
    regs 22#5 (by decide),
    regs 23#5 (by decide),
    regs 24#5 (by decide),
    regs 25#5 (by decide),
    regs 26#5 (by decide),
    regs 27#5 (by decide)⟩

#print axioms Here.launch
end Session
end Crypto.Kzg.G1Lincomb.ARM64
