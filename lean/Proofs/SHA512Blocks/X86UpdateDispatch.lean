import Proofs.SHA512Blocks.X86FinalHandoff

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86
open Crypto.Baseline (Authority)
open Crypto.SHA512Block.X86_64 (seedDecode seedCall MachineSeedAccess MachineSeedPath MachineSeedCallView
  SeedCallPlacement machineSeedCall_replays)
open Crypto.X86_64.FieldReplay (decodeAt)
open Crypto.SHA512CallerRebindImage.X86_64 (update)

def fullBuffers : List Instr :=
  [⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩, ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩,
    ⟨.mov .q (.reg .rax) (.reg .rdx), 3⟩, ⟨.shift .shl .q (.reg .rax) (.imm8 7#8), 4⟩,
    ⟨.bin .add .q (.reg .rbp) (.reg .rax), 3⟩]

def fullArgs := [storeCount (.reg .rdx), pointCount]
def fullTarget := seedCall 430#64

set_option maxRecDepth 8192 in
theorem fullDecode :
    (update.drop 45 |>.take 5).mapM seedDecode = some fullBuffers ∧
    decodeAt seedDecode update 166 = some (storeCount (.reg .rdx)) ∧
    decodeAt seedDecode update 170 = some pointCount ∧
    decodeAt seedDecode update 173 = some fullTarget := by decide +kernel

def fullCall (s : Cpu) := run fullArgs s
def fullEntry (s : Cpu) := step fullTarget (fullCall s)

theorem fullCount (s : Cpu) (live : s.ms = none)
    (target : canonical ((fullCall s).rip + 5#64 + 430#64) = true) :
    (fullEntry s).regs.get .rdx = s.regs.get .rsp ∧
      (fullEntry s).mem.readSize .q ((fullEntry s).regs.get .rdx) = s.regs.get .rdx := by
  have args := dynamic_count_prepared s live
  have counts := preserves_countWord (fullCall s) (s.regs.get .rdx) 430#64
    (args.1.trans args.2.2.1.symm) args.2.1 args.2.2.2 target
  exact ⟨counts.1.trans args.2.2.1, counts.2⟩

theorem fullReplay (base : Val) (rights : Authority) (s : Cpu)
    (arguments : MachineSeedAccess seedDecode update base rights s fullArgs)
    (branch : SeedCallPlacement update base rights (fullCall s) 173 430#64) :
    MachineSeedPath seedDecode update base rights s (fullCall s) ∧
      MachineSeedCallView seedDecode update base rights (fullCall s) (fullEntry s) 430#64 :=
  ⟨MachineSeedPath.fragment arguments,
    machineSeedCall_replays seedDecode update base rights _ 173 430#64 (by decide) fullDecode.2.2.2 branch⟩

end Crypto.SHA512Blocks.X86_64.Caller
