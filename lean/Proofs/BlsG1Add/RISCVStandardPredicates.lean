import Proofs.BlsG1Add.RISCVStandardScanLoop
import Proofs.AES128CTR.RISCV64PublicFragment

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 5500000

namespace Crypto.BlsG1Add.Standard.RISCV64

open Crypto.BlsG1Add
open Crypto.BlsG1Add.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg reg_put reg_advance pc_put pc_advance reg_zero)
open Crypto.Poly1305.RISCV64 (execute scalar)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations runDecoded run_core)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.BlsFpNeg.ARM64 (readWords)

inductive Probe where
  | sameS | sameU | secondZero | firstZero

def Probe.compare : Probe → Bool
  | .sameS | .sameU => true
  | _ => false

def Probe.operands : Probe → Reg × Addr × Addr
  | .sameS => (13#5,192#64,240#64)
  | .sameU => (13#5,96#64,144#64)
  | .secondZero => (11#5,96#64,0#64)
  | .firstZero => (10#5,96#64,0#64)

def Probe.flag : Probe → Reg
  | .sameS => 14
  | .sameU => 15
  | .secondZero => 16
  | .firstZero => 17

def Probe.offset : Probe → Nat
  | .sameS => 6
  | .sameU => 52
  | .secondZero => 98
  | .firstZero => 130

def Probe.scanAt (p : Probe) := p.offset + if p.compare then 12 else 8
def Probe.finishAt (p : Probe) := p.scanAt + if p.compare then 26 else 16
def Probe.resume (p : Probe) := p.finishAt+8

def Probe.setup (p : Probe) : List Op :=
  let (r,x,y) := p.operands
  aesOps ([scalar (.addi 29 r x) 4] ++
    (if p.compare then [scalar (.addi 30 r y) 4] else []) ++
    [scalar (.addi 7 0 6#64) 2,scalar (.addi 5 0 0#64) 2])

def Probe.finish (p : Probe) : List Op :=
  [.setIfZero p.flag 5#5,.core (.core (.core (.sub p.flag 0 p.flag false)))]

theorem probe_sites (p : Probe) :
    checkFragment riscvSelectInstructions p.offset p.setup = true ∧
    checkFragment riscvSelectInstructions p.scanAt (aesOps (scanCode p.compare)) = true ∧
    checkFragment riscvSelectInstructions p.finishAt p.finish = true := by
  cases p <;> decide +kernel

def Probe.left (p : Probe) (s : CPU) := s.reg p.operands.1 + p.operands.2.1
def Probe.right (p : Probe) (s : CPU) := s.reg p.operands.1 + p.operands.2.2

def Probe.answer (p : Probe) (s : CPU) : Bool :=
  let left := (readWords s.mem (p.left s)).value
  if p.compare then left == (readWords s.mem (p.right s)).value else left == 0

structure ProbeRights (p : Probe) (s : CPU) : Prop where
  left : ∀ i : Fin 6, (Access.read (p.left s+BitVec.ofNat 64 (8 * Fin.val i)) .double).permitted s.mem = true
  right : p.compare = true →
    ∀ i : Fin 6, (Access.read (p.right s+BitVec.ofNat 64 (8 * Fin.val i)) .double).permitted s.mem = true

structure PreparedProbe (p : Probe) (s t : CPU) : Prop where
  memory : t.mem = s.mem
  left : t.reg 29#5 = p.left s
  right : p.compare = true → t.reg 30#5 = p.right s
  counter : t.reg 7#5 = 6#64
  accum : t.reg 5#5 = 0#64
  pc : t.pc = s.pc + BitVec.ofNat 64 (if p.compare then 12 else 8)
  saved : ∀ r : Reg, r ≠ 29#5 → r ≠ 30#5 → r ≠ 7#5 → r ≠ 5#5 → t.reg r = s.reg r

private theorem set_up (p : Probe) (s : CPU) : PreparedProbe p s (runDecoded p.setup s) := by
  have zero := show s.reg 0#5 = 0#64 from reg_zero s
  cases p <;> constructor
  all_goals try intros
  all_goals
    simp [Probe.setup,Probe.operands,Probe.left,Probe.right,Probe.compare,aesOps,runDecoded,Op.step,
      scalar, Crypto.Poly1305.RISCV64.scalar,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,reg_put,reg_advance,pc_put,
      pc_advance,zero,BitVec.add_assoc]
  all_goals try rfl
  all_goals simp_all [Probe.compare]

structure FinishedProbe (p : Probe) (s t : CPU) : Prop where
  memory : t.mem = s.mem
  pc : t.pc = s.pc+8#64
  flag : t.reg p.flag = mask (s.reg 5#5 == 0#64)
  saved : ∀ r : Reg, r ≠ p.flag → t.reg r = s.reg r

theorem finish_probe (p : Probe) (s : CPU) : FinishedProbe p s (runDecoded p.finish s) := by
  have zero := show s.reg 0#5 = 0#64 from reg_zero s
  cases p <;> constructor
  all_goals try intro r other
  all_goals
    by_cases same : s.reg 5#5 = 0#64 <;>
    simp [Probe.finish,Probe.flag,runDecoded,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step,reg_put,reg_advance,pc_put,pc_advance,zero,same,mask,BitVec.add_assoc]
  all_goals try rfl
  all_goals try simp_all
  all_goals split <;> simp_all [reg_zero,Probe.flag]

def probeResult (p : Probe) (s : CPU) := runDecoded p.finish (scanLoop p.compare (runDecoded p.setup s) 6)

structure ProbeResult (p : Probe) (s t : CPU) : Prop where
  memory : t.mem = s.mem
  pc : t.pc = s.pc + BitVec.ofNat 64 (p.resume - p.offset)
  flag : t.reg p.flag = mask (p.answer s)
  stable : ∀ r : Reg, r ≠ p.flag → r ≠ 5#5 → r ≠ 6#5 → r ≠ 7#5 →
    r ≠ 28#5 → r ≠ 29#5 → r ≠ 30#5 → t.reg r = s.reg r

theorem probe_effect (p : Probe) (s : CPU) : ProbeResult p s (probeResult p s) := by
  let t := runDecoded p.setup s
  let scanned := scanLoop p.compare t 6
  have ready : PreparedProbe p s t := set_up p s
  have run : ScanFacts p.compare t scanned 6 := scan_facts p.compare t ready.counter 6 (by decide)
  have done := finish_probe p scanned
  refine ⟨done.memory.trans (run.memory.trans ready.memory),?_,?_,
    fun r rf a b c d e f => (done.saved r rf).trans ((run.preserved r a b c d e f).trans (ready.saved r e f c a))⟩
  · change (runDecoded p.finish scanned).pc = _
    rw [done.pc,run.pc,if_pos rfl,ready.pc]
    cases p <;> simp [Probe.compare,Probe.resume,Probe.finishAt,Probe.scanAt,Probe.offset,BitVec.add_assoc]
  · change (runDecoded p.finish scanned).reg p.flag = _
    rw [done.flag,run.result,reduced_limbs _ _ ready.accum,ready.left,ready.memory]
    by_cases compare : p.compare = true
    · rw [if_pos compare,ready.right compare,Probe.answer,if_pos compare,show 0#64 = (0 : Addr) from rfl,equality_reduce]
    · rw [if_neg compare,Probe.answer,if_neg compare,show 0#64 = (0 : Addr) from rfl,zero_reduce]

theorem run_probe {initial s : CPU} (p : Probe) (placed : Placed initial s)
    (pc : s.pc = Image.selector.addr initial+BitVec.ofNat 64 p.offset) (rights : ProbeRights p s) :
    let t := runDecoded p.setup s
    let done := scanLoop p.compare t 6
    Path initial s (observations p.setup s ++ scanTrace p.compare t 6 ++ observations p.finish done) (probeResult p s) := by
  let t := runDecoded p.setup s
  let done := scanLoop p.compare t 6
  have prep := Path.one placed Image.selector (probe_sites p).1 pc
    (DataGrants.no_memory _ _ (by cases p <;> decide +kernel))
  have ready : PreparedProbe p s t := set_up p s
  have start : t.pc = Image.selector.addr initial+BitVec.ofNat 64 p.scanAt := by
    rw [ready.pc,pc,BitVec.add_assoc,← BitVec.ofNat_add,Probe.scanAt]
  have scanned := scan_path p.compare (prep.keeps_placed placed) start (probe_sites p).2.1 ready.counter
    ⟨fun i => by rw [ready.left,ready.memory]; exact rights.left i,
      fun compare i => by rw [ready.right compare,ready.memory]; exact rights.right compare i⟩ 6 (by decide)
  have known := scan_facts p.compare t ready.counter 6 (by decide)
  have endPC : done.pc = Image.selector.addr initial+BitVec.ofNat 64 p.finishAt := by
    rw [known.pc,if_pos rfl,start,BitVec.add_assoc]
    cases p <;> simp [Probe.compare,Probe.finishAt,Probe.scanAt,Probe.offset]
  have exit := Path.one ((prep.append scanned).keeps_placed placed) Image.selector (probe_sites p).2.2 endPC
    (DataGrants.no_memory _ _ (by cases p <;> decide +kernel))
  exact (prep.append scanned).append exit

end Crypto.BlsG1Add.Standard.RISCV64
