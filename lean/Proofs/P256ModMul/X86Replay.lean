import Proofs.P256ModMul.X86Program
import Proofs.X86_64.LocalReplay

namespace Crypto.P256.ModMul.X86_64

open X86 Crypto.X86_64
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)

abbrev decodeAt := LocalReplay.decodeAt instructions
abbrev loaded := LocalReplay.loaded instructions
abbrev fetch := LocalReplay.fetch instructions
abbrev Replay := LocalReplay.Replay instructions
abbrev ScheduledExecution := LocalReplay.ScheduledExecution instructions
abbrev DataGrants := LocalReplay.DataGrants
abbrev observe := LocalReplay.observe
theorem observe_append (left right : List Instr) (s : Cpu) :
    observe (left ++ right) s = observe left s ++ observe right (execute left s) :=
  LocalReplay.observe_append left right s

theorem data_grants_append (access : Authority) (left right : List Instr) (s : Cpu) :
    DataGrants access (left ++ right) s ↔
      DataGrants access left s ∧ DataGrants access right (execute left s) :=
  LocalReplay.data_grants_append access left right s

abbrev checkFragment := LocalReplay.checkFragment instructions
abbrev fragment_replay := @LocalReplay.fragment_replay instructions
abbrev fetch_loaded := @LocalReplay.fetch_loaded instructions

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem image_checked : checkFragment 0 code = true := by decide +kernel

end Crypto.P256.ModMul.X86_64
