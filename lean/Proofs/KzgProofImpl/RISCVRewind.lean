import Proofs.KzgProofImpl.RISCVQuotients
namespace Crypto.Kzg.ProofImpl.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.RISCV64.Linked (fragment_replay)
variable {c d : Context} {s t u v : CPU} {k : Site} {i : Nat} {op : Field} {x y : Fr}

open Crypto.Kzg.BatchInverse (scaled)

open Crypto.Kzg.BatchInverse (Stored stored_transfer)


def resetAt (b : Bool) : Nat := if b then 152 else 70
def resetTo (b : Bool) : Nat := if b then scanAt else startPC .shift

structure ToReset (c : Context) (s : CPU) (b : Bool) : Prop where
  running : Running c s
  pc : s.pc = c.base + BitVec.ofNat 64 (resetAt b)

variable {b : Bool}

open Crypto.X25519.Invert.RISCV64 (Op scalar)
theorem start_effect (s : CPU) :
    execute start s = (s.put 23#5 0).advance 2 := by
  rw [start_bytes]
  simp (config := {decide := true}) [startOps,execute,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.reg,CPU.put,CPU.advance]

def seeded (s : CPU) := execute start s

open Crypto.RISCV64.Linked (checkFragment)
theorem reset_ok (b : Bool) : checkFragment referenceImages () (resetAt b) rewind = true := by
  cases b
  · rw [show rewind = start by decide +kernel];exact fragments.startOK
  · exact fragments.rewindOK

def rewound (s : CPU) := execute rewind s
def rewindEvents (s : CPU) := observations rewind s

structure Rewound (b : Bool) (c : Context) (s t : CPU) (es : List (List Access)) : Prop where
  path : c.Path s es t
  stable : Outside c.frame.area (view s) (view t)
  after : AtIndex c t 0 (resetTo b)

theorem rewind_checked (h : ToReset c s b) :
    Rewound b c s (rewound s) (rewindEvents s) := by
  have r := h.running
  have a := r.active.ready
  have l := a.layout
  have same : rewind = start := by decide +kernel
  have eq : rewound s = seeded s := by rw [rewound,seeded,same]
  have regs : Registers c.entry (rewound s) := by
    rw [eq,seeded,start_effect]
    obtain ⟨a0,a1,a2,a3,a4,a5,a6⟩ := r.regs
    constructor <;> simp (config := {decide := true}) [CPU.advance,CPU.reg,CPU.put] at a0 a1 a2 a3 a4 a5 a6 ⊢ <;> assumption
  have mem : (rewound s).mem = s.mem := by rw [eq,seeded,start_effect];rfl
  have path : c.Path s (rewindEvents s) (rewound s) :=
    embed_main (fragment_replay (fragment _ _ _ (reset_ok b)) h.pc a.main a.exec (by rw [rewind_bytes];exact ⟨rfl,trivial⟩))
  refine ⟨path,fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) mem,
    ⟨⟨r.active.same path mem,regs⟩,?_,?_⟩⟩
  · rw [eq,seeded,start_effect]
    change s.pc + 2#64 = _
    rw [h.pc,BitVec.add_assoc];cases b <;> rfl
  · rw [eq,seeded,start_effect]
    simp (config := {decide := true}) [CPU.advance,CPU.reg,CPU.put]

theorem rewind_pair (h : ToReset c s b) (g : ToReset d t b) (same : Public c d) :
    ∃ u v es, Rewound b c s u es ∧ Rewound b d t v es ∧ es.length ≤ 1 := by
  have pc : s.pc = t.pc := by rw [h.pc,g.pc,same.base]
  have pub : rewindEvents s = rewindEvents t := by
    rw [rewindEvents,rewindEvents,rewind_bytes]
    change [[Access.fetch s.pc 2]] = [[Access.fetch t.pc 2]]
    rw [pc]
  refine ⟨_,rewound t,_,rewind_checked h,?_,by change 1 ≤ 1;decide⟩
  rw [pub];exact rewind_checked g

end Crypto.Kzg.ProofImpl.RISCV64
