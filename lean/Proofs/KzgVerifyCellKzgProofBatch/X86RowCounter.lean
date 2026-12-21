import Proofs.KzgVerifyCellKzgProofBatch.X86RowReport

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 4000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Rows

open Blocks (Context Installed)
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Kzg.Challenge.X86_64 (store_imm_q)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

inductive Counter where
  | restart (proof : Bool)
  | increment (r : Rows)

namespace Counter

def loop : Counter → Rows
  | .restart proof => if proof then .proofs else .cells
  | .increment r => r

def start : Counter → Nat
  | .restart proof => Edge.offset (.beginLoop proof)
  | .increment r => (site r).increment

def ops : Counter → List Instr
  | .restart _ => reset
  | .increment r => back r

def value (k : Counter) (s : Cpu) : BitVec 64 :=
  match k with
  | .restart _ => 0
  | .increment _ => index s + 1

def out (k : Counter) (s : Cpu) := execute k.ops s

structure At (c : Context) (k : Counter) (s : Cpu) : Prop where
  pc : s.rip = c.base + BitVec.ofNat 64 k.start
  image : Installed c s
  live : s.ms = none
  target : canonical (c.base + BitVec.ofNat 64 (site k.loop).start) = true
  rights : Native.Rights c.auth s k.ops

variable {c : Context} {s t : Cpu} {k : Counter}

theorem At.targetBack {r : Rows} (h : At c (.increment r) s) :
    canonical (s.rip + (site r).backDelta) = true := by
  rw [h.pc,start,(site r).back]
  exact h.target

theorem At.effect (h : At c k s) :
    let u := k.out s
    u.rip = c.base + BitVec.ofNat 64 (site k.loop).start ∧
    Arrays.Keep s u ∧ u.mem = s.mem.writeSize .q (addr s) (k.value s) ∧ index u = k.value s := by
  cases k with
  | restart proof =>
    simp only [out,ops,reset,execute,Arrays.clear,List.foldl_cons,List.foldl_nil]
    simp (disch := exact h.live) only [fromReg,store_imm_q]
    cases proof <;> simp (config := {decide := true}) [Arrays.Keep,value,addr,index,h.pc,
      loop,start,Edge.offset,site,BitVec.add_assoc,Crypto.X86_64.read64_write64]
  | increment r =>
    simp only [out,ops,advance _ _ h.live h.targetBack,increased _ h.live,loop,value,h.pc,start,(site r).back]
    simp [Arrays.Keep,index,addr,Crypto.X86_64.read64_write64]

theorem At.path (h : At c k s) :
    Path c s (Native.eventsFor k.ops s) (k.out s) := by
  cases k with
  | restart p => exact Edge.replay (.beginLoop p) _ h.pc h.image h.rights
  | increment r => exact replay r .back _ h.pc h.image h.rights

theorem At.paired (h : At c k s) (g : At c k t) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ log, Path c s log (k.out s) ∧ Path c t log (k.out t) ∧ log.length = k.ops.length := by
  have pc := h.pc.trans g.pc.symm
  have eq : Native.eventsFor k.ops s = Native.eventsFor k.ops t := by
    cases k with
    | restart _ =>
      change rangeEvents reset s = rangeEvents reset t
      simp (config := {decide := true}) [rangeEvents,reset,Arrays.clear,fromReg,pc,sp,
        Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,
        Crypto.X86_64.operandAccess,Ea.addr,Ea.offset,Size.bytes]
    | increment r =>
      have same : ∀ u, Native.eventsFor (back r) u = rangeEvents (back r) u := by
        intro u
        cases r <;> rfl
      rw [ops,same,same]
      exact (same_trace r s t h.live g.live pc sp).2
  refine ⟨_,h.path,eq.symm ▸ g.path,?_⟩
  cases k <;> rfl

#print axioms At.effect
#print axioms At.paired
end Counter
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Rows
