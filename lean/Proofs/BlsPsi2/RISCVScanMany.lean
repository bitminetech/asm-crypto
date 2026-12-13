import Proofs.BlsPsi2.RISCVScan
import Proofs.AES128CTR.RISCV64OperandGrants

namespace Crypto.BlsPsi2.RISCV64

open Crypto.RISCV64 (Addr CPU Access Reg reg_advance pc_advance pc_put pc_write)
open Crypto.AES128CTR.RISCV64 (Op runDecoded observations run_append observations_append DataGrants data_grants_append)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay Loaded fragment_replay)
open Crypto.Poly1305.RISCV64 (CodeGrants scalar)
open Crypto.BlsPsi2.RISCVScalar (addImmediate)

def scanMany (s : CPU) : Nat → CPU
  | 0 => s
  | n+1 => scanner (scanMany s n)

def reduce (s : CPU) : Nat → Addr
  | 0 => s.reg 5
  | n+1 => reduce s n ||| s.mem.read64 (s.reg 29+BitVec.ofNat 64 (8*n))

structure ScanFacts (s t : CPU) (n : Nat) : Prop where
  pc : t.pc = if n = 12 then s.pc+16#64 else s.pc
  count : t.reg 7 = BitVec.ofNat 64 (12-n)
  input : t.reg 29 = s.reg 29+BitVec.ofNat 64 (8*n)
  accumulator : t.reg 5 = reduce s n
  mem : t.mem = s.mem
  stable : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 29 → t.reg r = s.reg r

attribute [local irreducible] scanMany in
theorem scan_many (s : CPU) (count : s.reg 7 = 12#64) (n : Nat) (fits : n ≤ 12) :
    ScanFacts s (scanMany s n) n := by
  induction n with
  | zero => rw [scanMany]; exact ⟨rfl,count,(BitVec.add_zero _).symm,rfl,rfl,fun _ _ _ _ _ => rfl⟩
  | succ n ih =>
    let t := scanMany s n
    have older : ScanFacts s t n := ih (by omega)
    have counter : t.reg 7 = BitVec.ofNat 64 (12-(n+1)+1) := by
      rw [older.count,show 12-n = 12-(n+1)+1 by omega]
    have step := scan_step t (by omega : 12-(n+1) < 12) counter
    rw [scanMany]
    refine ⟨?_,step.count,?_,?_,step.mem.trans older.mem,?_⟩
    · rw [step.pc,older.pc,if_neg (by omega : n ≠ 12)]
      by_cases done : n+1 = 12
      · rw [if_pos done,if_pos (by omega : 12-(n+1) = 0)]
      · rw [if_neg done,if_neg (by omega : 12-(n+1) ≠ 0)]
    · rw [step.input,older.input,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    · rw [step.accum,older.accumulator,older.mem,older.input]
      rfl
    · exact fun r a b c d => (step.stable r a b c d).trans (older.stable r a b c d)

def scanEvents (pc src : Addr) : List (List Access) :=
  [[.fetch pc 4,.read src .double],[.fetch (pc+4#64) 4],[.fetch (pc+8#64) 2],
    [.fetch (pc+10#64) 2],[.fetch (pc+12#64) 4]]

def scanSchedule (pc src : Addr) : Nat → List (List Access)
  | 0 => []
  | n+1 => scanSchedule pc src n ++ scanEvents pc (src+BitVec.ofNat 64 (8*n))

private theorem scan_packet_grants (s : CPU)
    (ok : (Access.read (s.reg 29) .double).permitted s.mem = true) : DataGrants scanPacket s := by
  let load : Op := .core (scalar (.load .double 6 29 0#64) 4)
  let rest : List Op := scanPrefix.drop 1 ++ [scanBranch]
  rw [show scanPacket = [load] ++ rest from rfl,data_grants_append]
  refine ⟨⟨?_,trivial⟩,DataGrants.no_memory _ _ rfl⟩
  change ((Access.read (s.reg 29+0#64) .double).permitted s.mem && true) = true
  rw [BitVec.add_zero,ok]
  rfl

private theorem scan_packet_events (s : CPU) : observations scanPacket s = scanEvents s.pc (s.reg 29) := by
  simp only [scanPacket,scanPrefix,scanBranch,addImmediate,observations,scanEvents,List.cons_append,List.nil_append,
    Op.accesses,Op.step,Crypto.Poly1305.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.step,scalar,
    Crypto.RISCV64.Op.accesses,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.CPU.advance,
    Crypto.RISCV64.CPU.put,pc_advance,pc_put,pc_write,BitVec.add_zero,BitVec.add_assoc]
  rfl

private theorem scanner_run (s : CPU) : Crypto.P256.ModAdd.RISCV64.execute scanPacket s = scanner s := by
  change runDecoded scanPacket s = scanner s
  rw [scanPacket,run_append,scanner]
  rfl

private theorem scan_replay {base : Addr} {s : CPU} (pc : s.pc = base+38#64)
    (loaded : Loaded riscvInstructions base s.mem) (text : CodeGrants riscvInstructions base s)
    (read : (Access.read (s.reg 29) .double).permitted s.mem = true) :
    Replay riscvInstructions base s (scanEvents s.pc (s.reg 29)) (scanner s) := by
  have path := fragment_replay scan_image pc loaded text (scan_packet_grants s read)
  rw [scan_packet_events,scanner_run] at path
  exact path

theorem append_replay {base : Addr} {s t u : CPU} {head rest}
    (a : Replay riscvInstructions base s head t) (b : Replay riscvInstructions base t rest u) :
    Replay riscvInstructions base s (head ++ rest) u := by
  induction a with
  | nil => exact b
  | step fetched perm _ ih => exact .step fetched perm (ih b)

attribute [local irreducible] scanMany in
theorem scans_replay {base : Addr} {s : CPU} (pc : s.pc = base+38#64)
    (loaded : Loaded riscvInstructions base s.mem) (text : CodeGrants riscvInstructions base s)
    (ready : ∀ i < 12, (Access.read (s.reg 29+BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true)
    (counter : s.reg 7 = 12#64) (n : Nat) (fits : n ≤ 12) :
    Replay riscvInstructions base s (scanSchedule s.pc (s.reg 29) n) (scanMany s n) := by
  induction n with
  | zero => rw [scanMany]; exact .nil _
  | succ n ih =>
    let t := scanMany s n
    have before := ih (by omega)
    have now : ScanFacts s t n := scan_many s counter n (by omega)
    have same : t.pc = s.pc := now.pc.trans (if_neg (by omega))
    have p := scan_replay (same.trans pc) (now.mem.symm ▸ loaded) ⟨text.align,now.mem.symm ▸ text.executable⟩
      (by rw [now.input,now.mem]; exact ready n (by omega))
    rw [same,now.input] at p
    rw [scanMany]
    exact append_replay before p

end Crypto.BlsPsi2.RISCV64
