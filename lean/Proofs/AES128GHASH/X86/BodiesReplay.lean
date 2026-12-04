import Proofs.AES128GHASH.X86.Boundary

namespace AES128GHASH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event ScalarLeaf scalar_accesses_defined)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority)

def dataTrace : List Instr → Cpu → List DataAccess
  | [], _ => []
  | i :: rest, s => (accesses s i).getD [] ++ dataTrace rest (X86.step i s)

def observePath : List Instr → Cpu → List Event
  | [], _ => []
  | i :: rest, s => (s.rip, i, (accesses s i).getD []) :: observePath rest (X86.step i s)

theorem Replay.observations {base : Val} {authority : Authority} {s t : Cpu}
    {program : List Instr} {events : List Event} (path : Replay base authority s program events t) :
    events = observePath program s := by
  induction path with
  | nil => rfl
  | step _ _ _ _ recorded _ _ ih => simp only [observePath, recorded, Option.getD_some, ih]

theorem data_trace_append (front back : List Instr) (s : Cpu) :
    dataTrace (front ++ back) s = dataTrace front s ++ dataTrace back (execute front s) := by
  induction front generalizing s with
  | nil => rfl
  | cons i tail ih =>
    simp only [List.cons_append, dataTrace, ih, execute, List.foldl_cons, List.append_assoc]

private theorem no_data_reg_list (ops : List Instr) (s : Cpu)
    (none : ∀ i ∈ ops, ∀ t : Cpu, accesses t i = some []) :
    DataGrants a ops s := by
  induction ops generalizing s with
  | nil => trivial
  | cons op rest ih =>
    exact ⟨register_only_grant (none op (List.mem_cons_self ..) s),
      ih _ (fun i h => none i (List.mem_cons_of_mem _ h))⟩

private theorem emptyGate_checked : checkFragment 0x2b emptyGate = true := by decide +kernel
private theorem fullGate_checked : checkFragment 0x34 fullGate = true := by decide +kernel

theorem replay_empty_gate {base : Val} {authority : Authority} {s : Cpu}
    (pc : s.rip = base + 0x2b#64) (code : CodeAuthority imageBytes base authority)
    (loaded : loaded base s) (targets : TargetAddresses base) (live : s.ms = none) (df : s.flags.df = false) :
    ∃ events, Replay base authority s emptyGate events (execute emptyGate s) := by
  have grant : DataGrants authority emptyGate s := by
    apply no_data_reg_list
    intro i held cpu
    simp only [emptyGate, List.mem_cons, List.not_mem_nil, or_false] at held
    rcases held with rfl | rfl <;> rfl
  have here : canonical (s.rip + 173#64) = true := by
    rw [pc, BitVec.add_assoc]
    exact targets.done
  exact replay_fragment emptyGate_checked pc loaded code grant (empty_gate_effect s live here).2.live df

theorem replay_full_gate {base : Val} {authority : Authority} {s : Cpu}
    (pc : s.rip = base + 0x34#64) (code : CodeAuthority imageBytes base authority)
    (loaded : loaded base s) (targets : TargetAddresses base) (live : s.ms = none) (df : s.flags.df = false) :
    ∃ events, Replay base authority s fullGate events (execute fullGate s) := by
  have grant : DataGrants authority fullGate s := by
    apply no_data_reg_list
    intro i held cpu
    simp only [fullGate, List.mem_cons, List.not_mem_nil, or_false] at held
    rcases held with rfl | rfl <;> rfl
  have here : canonical (s.rip + 39#64) = true := by
    rw [pc, BitVec.add_assoc]
    exact targets.block
  exact replay_fragment fullGate_checked pc loaded code grant (full_gate_effect s live here).2.live df

theorem replay_gates {base : Val} {authority : Authority} {s : Cpu}
    (pc : s.rip = base + 0x2b#64) (code : CodeAuthority imageBytes base authority)
    (image : loaded base s) (targets : TargetAddresses base) (live : s.ms = none) (df : s.flags.df = false)
    (nonempty : count s ≠ 0#64) :
    ∃ events, Replay base authority s (emptyGate ++ fullGate) events (guards s) := by
  obtain ⟨_, first⟩ := replay_empty_gate pc code image targets live df
  obtain ⟨nextPC, frame⟩ := gate_continues pc targets live nonempty
  obtain ⟨_, second⟩ := replay_full_gate nextPC code (first.keeps_code code image) targets frame.live (frame.direction.trans df)
  exact ⟨_, first.append second⟩

#print axioms replay_gates
end AES128GHASH.X86_64
