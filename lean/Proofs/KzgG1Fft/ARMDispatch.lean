import Proofs.KzgG1Fft.ARMJoint
import Proofs.KzgG1Fft.Prelude

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.ARM64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Crypto.Kzg.BatchInverse (Outside write_of_perm exec_of_perm)
open Arm64 Crypto.ARM64.Imported

variable {c : Context} {s t : State}

def reversalBase (base : Address) := base + BitVec.ofInt 64 Image.arm64ReversalDelta

abbrev Fixed (c : Context) := Immutable c.req c.frame

theorem Ready.next {es : Events} (h : Ready c s) (path : c.Path s es t) : Ready c t := by
  have perm := path.keeps_permissions
  refine ⟨h.layout,path.keeps_code h.code,?_,
    fun p hp => (write_of_perm perm _ _).trans (h.write p hp)⟩
  intro p hp
  exact Crypto.BlsFp2Inverse.ARM64.keeps_read path p 1 (h.read p hp)


structure Opened (c : Context) : Prop where
  init : Initialized c (captured c)
  path : c.Path c.entry (entryEvents c) (captured c)
  away : Outside c.frame.area (view c.entry) (view (captured c))
  inputs : c.req.Inputs (view c.entry)
  entry : Ready c c.entry

theorem Joint.opened (j : Joint) (b : Bool) : Opened (j.ctx b) := by
  obtain ⟨p,i,h⟩ := (j.ready b).reserve (j.alive b)
  exact ⟨i,p,h,j.inputs b,j.ready b⟩

open Crypto.ChaCha20.ARM64 (execute)
def reverseJump (s : State) := execute (callAt 52 Image.arm64ReversalDelta) s
def reverseEvents (s : State) := [instructionObservation (callAt 52 Image.arm64ReversalDelta) s]

def atReversal (c : Context) := reverseJump (captured c)
def prefixEvents (c : Context) := entryEvents c ++ reverseEvents (captured c)

structure Dispatched (c : Context) (s : State) : Prop where
  opened : Opened c
  path : c.Path c.entry (prefixEvents c) s
  ready : Ready c s
  saved : Saved c.entry s
  away : Outside c.frame.area (view c.entry) (view s)
  pc : s.pc = reversalBase c.base
  stack : s.sp = c.frame.low
  ret : s.readReg64 .lr = c.base + 56#64
  live : Live s
  vals : s.readReg64 .x19 = c.req.vals
  size : s.readReg64 .x20 = BitVec.ofNat 64 c.req.n
  roots : s.readReg64 .x21 = c.req.table
  space : s.readReg64 .x22 = c.frame.low
  state : s.readReg64 .x0 = c.req.vals
  count : s.readReg64 .x1 = c.req.count
  stride : s.readReg64 .x2 = strideAt c

theorem branch_raw (base : Address) (off : Nat) (d : Int) (u : State)
    (pc : u.pc = base + BitVec.ofNat 64 off) :
    let t := execute (callAt off d) u
    t.pc = base + BitVec.ofInt 64 d ∧ t.readReg64 .lr = base + BitVec.ofNat 64 (off+4) ∧
    t.sp = u.sp ∧ t.mem = u.mem ∧ t.status = u.status ∧
    ∀ i : BitVec 5, i ≠ 30#5 → t.regs.regs i = u.regs.regs i := by
  have target : u.pc + BitVec.ofInt 64 (d - off) = base + BitVec.ofInt 64 d := by
    rw [pc,BitVec.add_assoc,← BitVec.ofInt_natCast,← BitVec.ofInt_add,← add_sub_assoc,add_sub_cancel_left]
  simp only [callAt,Crypto.Poly1305.ARM64.call_state,target]
  refine ⟨rfl,?_,rfl,rfl,rfl,?_⟩
  · simp [State.setPC,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,pc,BitVec.add_assoc,BitVec.ofNat_add]
  · intro i ne
    simp [State.setPC,State.writeReg64,RegFile.write,ne]

theorem jump_result (c : Context) (u : State) (pc : u.pc = c.base + 52#64) :
    let t := reverseJump u

    t.pc = reversalBase c.base ∧ t.readReg64 .lr = c.base + 56#64 ∧ t.sp = u.sp ∧ t.mem = u.mem ∧
    t.status = u.status ∧ ∀ i : BitVec 5, i ≠ 30#5 → t.regs.regs i = u.regs.regs i := by
  exact branch_raw c.base 52 Image.arm64ReversalDelta u pc

theorem Opened.dispatch (a : Opened c) : Dispatched c (atReversal c) := by
  have r := a.entry.next a.path
  have i := a.init
  have size := i.size.trans ((r.layout.length_same a.entry.outside).trans a.inputs.size)
  obtain ⟨pc,ret,sp,mem,live,regs⟩ := jump_result c _ i.pc
  have path : c.Path (captured c) (reverseEvents (captured c)) (atReversal c) := by
    have check : Crypto.Poly1305.ARM64.decodeAt wrapper 52 = some (callAt 52 Image.arm64ReversalDelta) :=
      fragments.reversalCallOK
    exact jump check (.call _) i.pc (by decide) r.code i.live (live.trans i.live)
  have save : Saved c.entry (atReversal c) := by
    intro p _
    have eq : view (atReversal c) = savedMemory c.entry := by
      unfold atReversal view
      rw [mem]
      exact i.memory
    exact congrArg (fun m : Arm64.Memory => m.cells p) eq
  have out : Outside c.frame.area (view c.entry) (view (atReversal c)) := by
    unfold view atReversal
    rw [mem]
    exact a.away
  exact ⟨a,a.path.append path,r.next path,save,out,pc,sp.trans i.stack,ret,live.trans i.live,
    (regs 19#5 (by decide)).trans i.vals,
    (regs 20#5 (by decide)).trans size,
    (regs 21#5 (by decide)).trans i.roots,
    (regs 22#5 (by decide)).trans i.localBase,
    (regs 0#5 (by decide)).trans i.state,
    (regs 1#5 (by decide)).trans i.count,
    (regs 2#5 (by decide)).trans i.stride⟩

theorem prefix_public {d : Context} (same : Public c d) (h : Ready c c.entry) (k : Ready d d.entry)
    (lc : Live c.entry) (ld : Live d.entry) (a : Opened c) (b : Opened d) :
    prefixEvents c = prefixEvents d ∧ (prefixEvents c).length ≤ 25 := by
  obtain ⟨eq,cost⟩ := entry_public same h k lc ld
  have pc : (captured c).pc = (captured d).pc := by rw [a.init.pc,b.init.pc,same.base]
  have sp : (captured c).sp = (captured d).sp := by rw [a.init.stack,b.init.stack,same.stack]
  rw [prefixEvents,prefixEvents,List.length_append]
  constructor
  · rw [eq]
    simp (config := {decide := true}) [reverseEvents,instructionObservation,callAt,dataAccesses,execInstWithSvc,
      State.advancePC,State.setPC,State.writeReg64,pc,sp]
  · exact Nat.add_le_add_right cost 1


#print axioms Opened.dispatch
#print axioms prefix_public

end Crypto.Kzg.G1Fft.ARM64
