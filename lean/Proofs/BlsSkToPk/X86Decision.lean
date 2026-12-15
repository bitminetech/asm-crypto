import Proofs.BlsSkToPk.X86Parser

namespace Crypto.BlsSkToPk.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq)
set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

variable {base : Val} {a : Authority} {s t : Cpu}

def gateTrace (base : Val) : List Event :=
  [(base+35#64,⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩,[]),
   (base+38#64,⟨.jcc .ne 289#64,6⟩,[])]

theorem gate_segment (pc : t.rip = base + 35#64) (live : t.ms = none)
    (code : loaded instructions base t) (rights : CodeAuthority instructions base a)
    (target : canonical (base + 333#64) = true) :
    Both base a t (gateTrace base) (execute gate t) ∧ Branch t (execute gate t) := by
  have ok := branch t live (by rw [pc,BitVec.add_assoc]; exact target)
  have grants : DataGrants a gate t := by
    rw [gate_bytes]
    exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  have run := fragment_replay fragments.2.2.1 pc code rights grants ok.live
  have ev : parentTrace gate t = gateTrace base := by
    simp only [gate_bytes,parentTrace,observes_eq,key_test _ live,keyTested,pc,BitVec.add_assoc]
    rfl
  rw [ev] at run
  exact ⟨Both.main run,ok⟩

def decided (base : Val) (s : Cpu) := execute gate (parsedState base s)
def decisionTrace (base : Val) (s : Cpu) := parseTrace base s ++ gateTrace base

def destination (base : Val) (ok : Bool) := base + if ok then 44#64 else 333#64

structure Selected (base : Val) (s u : Cpu) : Prop where
  pc : u.rip = destination base (accepted (key s))
  result : u.regs.get .rax = status (key s)
  stack : u.regs.get .rsp = (layoutAt s).low
  live : u.ms = none
  output : u.regs.get .rbp = s.regs.get .rsi
  memory : Parsed (key s) (layoutAt s) (byteView (launch base s).mem) (byteView u.mem)

theorem selection {u : Cpu} (h : Decided base s t) (b : Branch t u) : Selected base s u := by
  refine ⟨?_,by rw [b.regs,h.result],by rw [b.regs,h.stack],b.live,by rw [b.regs,h.output],by rw [b.mem];exact h.memory⟩
  rw [b.pc,h.pc,h.result,accepted_status]
  generalize accepted (key s) = ok
  cases ok <;> simp [destination,BitVec.add_assoc]

theorem gate_path (r : ParserResources base a s)
    (pc : s.rip = base) (live : s.ms = none)
    (code : loaded instructions base s) (rights : CodeAuthority instructions base a)
    (target : canonical (secretBase base) = true) :
    Both base a s (decisionTrace base s) (decided base s) ∧
    Selected base s (decided base s) := by
  obtain ⟨first,h⟩ := parse_path r pc live code rights target
  have valid := (first.standard s).keeps_code ⟨rights.code,rights.separate⟩ code
  obtain ⟨step,b⟩ := gate_segment h.pc h.live valid rights (rights.code 333 (by decide +kernel)).1
  exact ⟨first.append step,selection h b⟩

end Crypto.BlsSkToPk.X86_64
