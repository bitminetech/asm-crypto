import Proofs.BlsFastAggregateVerifyCached.RISCVZero
import Proofs.BlsG1Double.RISCVLoopPath

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64.Scan

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.AES128CTR.RISCV64 (runDecoded observations run_core observations_length)
open Crypto.BlsG1Double.RISCV64 (loop testCycle scan_loop loopEvents test_grants aesOps)
open Crypto.BlsFastAggregateVerifyCached.Image

def Reads (s : CPU) (address : Addr) :=
  ∀ i < 6, (Access.read (address+BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true

theorem cycle_path (s : CPU) {base : Addr} (pc : s.pc = base + 394#64)
    (code : CodeLoadedAt base s) (exec : CodeGrants riscvInstructions base s)
    (count : s.reg 7#5 = 6#64) (read : Reads s (s.reg 29#5))
    (n : Nat) (bound : n ≤ 6) :
    Replay base s (loopEvents testCycle s n) (loop testCycle n s) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    have prior := ih (by omega)
    obtain ⟨text,rights⟩ := prior.keeps_code code exec
    obtain ⟨data,site⟩ := scan_loop s count n (by omega)
    rw [if_neg (by omega : n ≠ 6),pc] at site
    have allowed := test_grants (loop testCycle n s) (by
      rw [data.cursor,data.memory];exact read n bound)
    have next := fragment_replay checked.2.1 site text rights allowed
    rw [bodyCode,run_core] at next
    exact prior.append next

def scanLog (s : CPU) := observations prefixCode s ++ loopEvents testCycle (prepared s) 6 ++
  observations tailCode (scanned s)

theorem path (s : CPU) {base : Addr} (pc : s.pc = base+386#64)
    (image : CodeLoadedAt base s) (code : CodeGrants riscvInstructions base s)
    (read : Reads s (s.reg 2#5+96#64)) :
    Replay base s (scanLog s) (tested s) := by
  have head := fragment_replay checked.1 pc image code (by exact ⟨rfl,rfl,rfl,trivial⟩)
  obtain ⟨src,num,_,site,mem,_⟩ := start s
  obtain ⟨text,rights⟩ := head.keeps_code image code
  have body := cycle_path (prepared s) (base := base) (by rw [site,pc,BitVec.add_assoc];rfl)
    text rights num (by unfold Reads;rw [src,mem];exact read) 6 le_rfl
  obtain ⟨text',rights'⟩ := body.keeps_code text rights
  have here : (scanned s).pc = base+410#64 := by rw [(scan_result s).2.1,pc,BitVec.add_assoc];rfl
  exact (head.append body).append (fragment_replay checked.2.2 here text' rights' ⟨rfl,trivial⟩)

theorem cycle_events (s : CPU) :
    observations (aesOps testCycle) s = [[.fetch s.pc 4,.read (s.reg 29#5 + 0#64) .double],
      [.fetch (s.pc+4#64) 4],[.fetch (s.pc+4#64+4#64) 2],
      [.fetch (s.pc+4#64+4#64+2#64) 2],[.fetch (s.pc+4#64+4#64+2#64+2#64) 4]] := rfl

theorem cycle_public {s t : CPU} (pc : s.pc = t.pc) (src : s.reg 29#5 = t.reg 29#5)
    (num : s.reg 7#5 = 6#64) (num' : t.reg 7#5 = 6#64) (n : Nat) (bound : n ≤ 6) :
    loopEvents testCycle s n = loopEvents testCycle t n ∧ (loopEvents testCycle s n).length = 5*n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨left,lpc⟩ := scan_loop s num n (by omega)
    obtain ⟨right,rpc⟩ := scan_loop t num' n (by omega)
    obtain ⟨eq,len⟩ := ih (by omega)
    rw [loopEvents,loopEvents,List.length_append,len,eq,cycle_events,cycle_events,left.cursor,right.cursor,
      lpc,rpc,src,pc,Nat.mul_succ]
    exact ⟨rfl,rfl⟩

theorem public_log {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    scanLog s = scanLog t ∧ (scanLog s).length = 34 := by
  obtain ⟨a,b,_,c,_⟩ := start s
  obtain ⟨d,f,_,g,_⟩ := start t
  obtain ⟨eq,len⟩ := cycle_public (by rw [c,g,pc]) (by rw [a,d,sp]) b f 6 le_rfl
  have head (x : CPU) : observations prefixCode x =
      [[.fetch x.pc 4],[.fetch (x.pc+4#64) 2],[.fetch (x.pc+4#64+2#64) 2]] := rfl
  have last (x : CPU) : observations tailCode x = [[.fetch x.pc 4]] := rfl
  unfold scanLog
  rw [List.length_append,List.length_append,len,eq,head,head,last,last,
    (scan_result s).2.1,(scan_result t).2.1,pc]
  exact ⟨rfl,rfl⟩

#print axioms cycle_path
#print axioms path
#print axioms cycle_events
#print axioms cycle_public
#print axioms public_log

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Scan
