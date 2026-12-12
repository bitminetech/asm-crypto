import Proofs.KzgRootsOfUnity.Qualified.X86PrepareData
import Proofs.KzgRootsOfUnity.Qualified.X86CallArgs

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)

private theorem keep_data_head {a : Authority} {s : Cpu} {op : Instr} {rest : List Instr}
    (one : DataGrants a [op] s) (following : DataGrants a rest (step op s)) :
    DataGrants a (op :: rest) s := ⟨one.1, following⟩

private theorem load_pc {base : Val} {s : Cpu} (r : GPR) (pc off : Nat) (live : s.ms = none)
    (placed : s.rip = base + BitVec.ofNat 64 pc) (forward : pc + 7 ≤ x86ExponentOffset + off) :
    (step (loadWord r off pc) s).rip = base + BitVec.ofNat 64 (pc + 7) := by
  rw [load_effect s r pc off base live placed forward]
  change s.rip + BitVec.ofNat 64 7 = _
  rw [placed, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem load_live {base : Val} {s : Cpu} (r : GPR) (pc off : Nat) (live : s.ms = none)
    (placed : s.rip = base + BitVec.ofNat 64 pc) (forward : pc + 7 ≤ x86ExponentOffset + off) :
    (step (loadWord r off pc) s).ms = none := by
  rw [load_effect s r pc off base live placed forward]
  exact live

theorem load_sequence {base : Val} {s t : Cpu} {order : Nat} (c : Invocation base s order)
    (pc : t.rip = base + 0x18#64) (live : t.ms = none) :
    DataGrants c.authority exponentLoads t := by
  let a := step (loadWord .r8 0 0x18) t
  let b := step (loadWord .r9 8 0x1f) a
  let d := step (loadWord .r10 16 0x26) b
  have aPc : a.rip = base + 0x1f#64 := load_pc .r8 0x18 0 live pc (by decide +kernel)
  have aLive : a.ms = none := load_live .r8 0x18 0 live pc (by decide +kernel)
  have bPc : b.rip = base + 0x26#64 := load_pc .r9 0x1f 8 aLive aPc (by decide +kernel)
  have bLive : b.ms = none := load_live .r9 0x1f 8 aLive aPc (by decide +kernel)
  have dPc : d.rip = base + 0x2d#64 := load_pc .r10 0x26 16 bLive bPc (by decide +kernel)
  exact keep_data_head (load_word_data c .r8 0 0x18 pc (by decide +kernel) (by decide))
    (keep_data_head (load_word_data c .r9 8 0x1f aPc (by decide +kernel) (by decide))
      (keep_data_head (load_word_data c .r10 16 0x26 bPc (by decide +kernel) (by decide))
        (load_word_data c .r11 24 0x2d dPc (by decide +kernel) (by decide))))

private theorem store_state (s : Cpu) (r : GPR) (off width : Nat) (live : s.ms = none) :
    (step (storeWord r off width) s).regs.get .rsp = s.regs.get .rsp ∧
    (step (storeWord r off width) s).ms = none := by rw [store_effect s r off width live]; exact ⟨rfl, live⟩

theorem store_sequence {base : Val} {s t : Cpu} {order : Nat} (c : Invocation base s order)
    (stack : t.regs.get .rsp = locals s) (live : t.ms = none) :
    DataGrants c.authority exponentStores t := by
  let a := step (storeWord .r8 0 4) t
  let b := step (storeWord .r9 8 5) a
  let d := step (storeWord .r10 16 5) b
  have aFacts := store_state t .r8 0 4 live
  have bFacts := store_state a .r9 8 5 aFacts.2
  have dFacts := store_state b .r10 16 5 bFacts.2
  have aSp : a.regs.get .rsp = locals s := aFacts.1.trans stack
  have bSp : b.regs.get .rsp = locals s := bFacts.1.trans aSp
  have dSp : d.regs.get .rsp = locals s := dFacts.1.trans bSp
  exact keep_data_head (store_word_data c .r8 0 4 stack (by decide))
    (keep_data_head (store_word_data c .r9 8 5 aSp (by decide))
      (keep_data_head (store_word_data c .r10 16 5 bSp (by decide))
        (store_word_data c .r11 24 5 dSp (by decide))))

theorem generator_call_data {base : Val} {s t : Cpu} {order : Nat} (c : Invocation base s order)
    (pc : t.rip = base + 0x56#64) (stack : t.regs.get .rsp = locals s) (live : t.ms = none) :
    DataGrants c.authority (prepareGenerator ++ [nearCall x86FromU64Delta x86FromU64Call]) t := by
  rw [data_grants_append]
  have sp : (execute prepareGenerator t).regs.get .rsp = locals s := by
    rw [generator_args pc live]
    simpa using stack
  exact ⟨⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩,
    call_data c x86FromU64Delta x86FromU64Call sp⟩

end Crypto.Kzg.RootsOfUnity.Qualified.X86_64
