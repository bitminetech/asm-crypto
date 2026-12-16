import Proofs.KzgComputeChallenge.RISCVEncodeNext
import Proofs.KzgComputeChallenge.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeChallenge.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Region → Prop}

open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.RISCV64 (Reg)

variable {base : Addr} {s u v out : CPU} {size k off : Nat}
    {c : Invocation rom base s size} {env : Environment rom base s size} {m n : Machine} {es : Record} {f : Trace} {image : HashImage}

open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)

def outputBytes (s u : CPU) (size : Nat) :=
  toLE 32 (readLimbs u.mem (buffers s size).output.base).value

theorem Preserved.bytes (same : Preserved c u v) : outputBytes s v size = outputBytes s u size := by
  unfold outputBytes
  rw [Crypto.Kzg.BlobToPoly.RISCV64.read_limbs_same (m := v.mem) (n := u.mem) c.mapping.output
    (by change 32 ≤ 32;decide) same.output]

def answer (u : CPU) (s : CPU) (size : Nat) :=
  (u.reg 10#5,if u.reg 10#5 = 0 then some (outputBytes s u size) else none)

structure Value (c : Invocation rom base s size) (u : CPU) : Prop where
  exactResult : reference size (inputBlob s) (commitment s) = answer u s size
  failure : u.reg 10#5 ≠ 0 → OutputSame c u

theorem Value.after (v₀ : Value c u) (same : Preserved c u v) (status : v.reg 10#5 = u.reg 10#5) :
    Value c v := by
  constructor
  · rw [v₀.exactResult,answer,answer,status,same.bytes]
  · intro bad
    exact same.same (v₀.failure (status ▸ bad))

theorem Value.space (v₀ : Value c u) (fit : required ≤ size) : u.reg 10#5 ≠ 1 := by
  have fst : (reference size (inputBlob s) (commitment s)).1 = u.reg 10#5 := congrArg Prod.fst v₀.exactResult
  rw [← fst,pipeline,if_neg (Nat.not_lt.mpr fit)]
  split <;> try split
  all_goals dsimp only <;> decide

structure Result (c : Invocation rom base s size) (out : CPU) : Prop extends Value c out where
  sufficient : required ≤ size → out.reg 10#5 ≠ 1
  link : out.pc = s.reg 1#5
  stack : out.reg 2#5 = s.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  fixedRegisters : ∀ r ∈ ([3#5, 4#5] : List Reg), out.reg r = s.reg r
  unchanged : ∀ p, (scope rom base s size).protected p → ¬(scope rom base s size).exclusive p → out.mem.cells p = s.mem.cells p

structure Restoring (c : Invocation rom base s size) (u : CPU) (off : Nat) : Prop where
  intact : Intact c u
  resume : Resume s s u
  pc : u.pc = base + BitVec.ofNat 64 off
  site : off = 150 ∨ off = 182 ∨ off = 214
  value : Value c u

def Execution (image : HashImage) (c : Invocation rom base s size) (env : Environment rom base s size) (events : Record) (out : CPU) :=
  ∃ es f m n u, events = es ++ record f ∧ Journey image c env es m u ∧
    SailWrapper env.schedule es.length m u f n out ∧ StateAgrees n out ∧ SystemRegistersAgree env.machine n

structure Done (image : HashImage) (c : Invocation rom base s size) (env : Environment rom base s size) (k : Nat)
    (events : Record) (out : CPU) : Prop where
  path : Execution image c env events out
  allowed : ∀ e ∈ events, e.owned (scope rom base s size)
  bound : events.length ≤ k
  result : Result c out

theorem Done.weaken {j : Nat} (r : Done image c env k es out) (larger : k ≤ j) :
    Done image c env j es out := ⟨r.path,r.allowed,Nat.le_trans r.bound larger,r.result⟩

theorem Restoring.complete (p : Advanced image c env k es m u)
    (h : Restoring c u off)
    (r : FinishRun (s := s) (env := env) (start := es.length) (mBit := m) (reversed := u) off f n out) :
    Done image c env (k + 16) (es ++ record f) out := by
  have eq (p : Address) (hit : (scope rom base s size).protected p) :
      out.mem.cells p = u.mem.cells p := r.cells p hit
  have value := h.value.after (Preserved.of_cells c eq) r.status
  have unchanged (p : Address) (hit : (scope rom base s size).protected p)
      (away : ¬(scope rom base s size).exclusive p) : out.mem.cells p = s.mem.cells p :=
    (eq p hit).trans (h.intact.shared p (hit.resolve_right away))
  have result : Result c out := by
    refine ⟨value,value.space,r.link,r.stack,r.saved,?_,unchanged⟩
    intro reg member
    refine (r.fixedRegs reg member).trans ?_
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl
    · exact h.resume.gp
    · exact h.resume.tp
  have final : f.length ≤ 16 := by rw [r.tracePublic];exact (by decide : 15 ≤ 16)
  refine ⟨⟨es,f,m,n,u,rfl,p.path,r.ran,r.alive,p.system.trans r.system⟩,?_,?_,result⟩
  · intro e hit
    rcases List.mem_append.mp hit with prior|next
    · exact p.allowed e prior
    · obtain ⟨zs,mem,rfl⟩ := List.mem_map.mp next
      intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact r.accesses zs mem b hb
  · rw [List.length_append,record_length]
    exact Nat.add_le_add p.bound final

theorem Restoring.exit (p : Advanced image c env k es m u) (h : Restoring c u off) :
    ∃ events out, Done image c env (k + 16) events out := by
  obtain ⟨f,n,out,run⟩ :=
    h.intact.finish c env es.length h.resume h.site h.pc p.state (env.board.of_system p.system)
  exact ⟨_,_,h.complete p run⟩

#print axioms Restoring.exit

end Crypto.Kzg.ComputeChallenge.RISCV64
