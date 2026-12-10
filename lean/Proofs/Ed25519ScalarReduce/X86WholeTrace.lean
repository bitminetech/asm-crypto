import Proofs.Ed25519ScalarReduce.X86Transcribed

namespace Crypto.Ed25519.ScalarReduce.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 4800000

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event)
open Crypto.X86_64.LocalReplay (observe)

def wholeEvents (base : Val) (s : Cpu) : List Event :=
  observe (setup ++ mulLowerArgs) s ++ [Site.lowerProduct.event (beforeFirst s)] ++
    observe ScalarMul.X86_64.code (lowerEntry base s) ++ observe mulUpperArgs (afterLower base s) ++
    [Site.upperProduct.event (beforeUpper base s)] ++ observe ScalarMul.X86_64.code (upperEntry base s) ++
    observe addArgs (afterUpper base s) ++ [Site.sum.event (beforeSum base s)] ++
    observe Crypto.Ed25519.ScalarAdd.X86_64.code (sumEntry base s) ++ observe finalArgs (afterSum base s) ++
    [Site.standardProduct.event (beforeFinal base s)] ++ observe ScalarMul.X86_64.code (finalEntry base s) ++
    observe release (afterFinal base s)

private theorem observed_count (code : List Instr) (s : Cpu) : (observe code s).length = code.length := by
  induction code generalizing s with
  | nil => rfl
  | cons i rest ih =>
    change (observe rest (step i s)).length + 1 = rest.length + 1
    rw [ih]

theorem whole_event_length (base : Val) (s : Cpu) : (wholeEvents base s).length =
    code.length + 3 * ScalarMul.X86_64.code.length + Crypto.Ed25519.ScalarAdd.X86_64.code.length := by
  unfold wholeEvents code
  simp only [List.length_append, observed_count, List.length_cons, List.length_nil]
  omega

attribute [local irreducible] afterLower afterUpper afterSum afterFinal beforeUpper beforeSum beforeFinal beforeFirst

theorem Invocation.whole_observed {base : Val} (call : Invocation base) :
    LinkedRun base call.authority call.cpu (wholeEvents base call.cpu) (afterReturn base call.cpu) := by
  let s := call.cpu
  obtain ⟨_, _, numeric⟩ := call.sum_words
  let bounds := call.sum_bounds numeric
  obtain ⟨_, _, low⟩ := call.lower_run
  obtain ⟨_, _, hi⟩ := call.upper_run
  obtain ⟨_, sum⟩ := call.sum_run bounds
  obtain ⟨_, _, final⟩ := call.final_run bounds
  obtain ⟨_, ret⟩ := final.return_run
  have initial : s.rip = base + BitVec.ofNat 64 0 := by simpa using call.entry
  have sLive : (execute (setup ++ mulLowerArgs) s).ms = none :=
    (congrArg Cpu.ms (prefix_effect s call.live)).trans call.first_arguments.2.2.2.2.2.2.2.2.2
  have prefixPath := call.entry_observed entry_sites.1 initial (call.code .entry) call.prefix_grants sLive
  rw [prefix_effect s call.live] at prefixPath
  have code_entry := call.code_rights .entry
  have args := call.first_arguments
  have j0 := call.call_path .lowerProduct (beforeFirst s) args.1 args.2.1 args.2.2.2.2.2.2.2.2.2
    (prefixPath.keeps_code code_entry (call.code .entry))
  have m0 := multiply_observed (base := base) (parent := call.authority) call.lower_input rfl
  rw [lower_input_state call] at m0
  have fromLower : execute ScalarMul.X86_64.code (lowerEntry base s) = afterLower base s := by unfold afterLower; rfl
  rw [fromLower] at m0
  have lower := (prefixPath.append j0).append m0
  have u := low.upper_arguments
  have beforeUp : execute mulUpperArgs (afterLower base s) = beforeUpper base s := by unfold beforeUpper; rfl
  have pointerUpper := call.entry_observed entry_sites.2.1 low.pc
    (lower.keeps_code code_entry (call.code .entry)) (upper_args_grants call _) ((congrArg Cpu.ms beforeUp).trans u.live)
  rw [beforeUp] at pointerUpper
  have atUpper := lower.append pointerUpper
  have j1 := call.call_path .upperProduct (beforeUpper base s) u.cursor u.stack u.live
    (atUpper.keeps_code code_entry (call.code .entry))
  have upperEntrance := atUpper.append j1
  let childU := call.upper_child u upperEntrance
  have m1 := multiply_observed (base := base) (parent := call.authority) childU rfl
  rw [upper_input_state call u upperEntrance] at m1
  have fromUpper : execute ScalarMul.X86_64.code (upperEntry base s) = afterUpper base s := by unfold afterUpper; rfl
  rw [fromUpper] at m1
  have upper := upperEntrance.append m1
  have a := hi.sum_arguments
  have beforeAdd : execute addArgs (afterUpper base s) = beforeSum base s := by unfold beforeSum; rfl
  have pointerSum := call.entry_observed entry_sites.2.2.1 hi.pc
    (upper.keeps_code code_entry (call.code .entry)) (addition_args_grants call _) ((congrArg Cpu.ms beforeAdd).trans a.live)
  rw [beforeAdd] at pointerSum
  have atSum := upper.append pointerSum
  have j2 := call.call_path .sum (beforeSum base s) a.cursor a.stack a.live
    (atSum.keeps_code code_entry (call.code .entry))
  have sumEntrance := atSum.append j2
  let childA := call.sum_child a sumEntrance bounds.left bounds.right
  have add := addition_observed (base := base) (parent := call.authority) childA rfl
  have childACpu : childA.cpu = sumEntry base s := rfl
  rw [childACpu] at add
  have fromSum : execute Crypto.Ed25519.ScalarAdd.X86_64.code (sumEntry base s) = afterSum base s := by unfold afterSum; rfl
  rw [fromSum] at add
  have added := sumEntrance.append add
  have f := sum.final_arguments
  have literal := final_arguments_granted call.authority _ sum.live
    (call.literal_write sum 32 (by decide)) (call.literal_write sum 40 (by decide))
    (call.literal_write sum 48 (by decide)) (call.literal_write sum 56 (by decide))
  have beforeStandard : execute finalArgs (afterSum base s) = beforeFinal base s := by unfold beforeFinal; rfl
  have pointerFinal := call.entry_observed entry_sites.2.2.2.1 sum.pc
    (added.keeps_code code_entry (call.code .entry)) literal ((congrArg Cpu.ms beforeStandard).trans f.live)
  rw [beforeStandard] at pointerFinal
  have atFinal := added.append pointerFinal
  have j3 := call.call_path .standardProduct (beforeFinal base s) f.cursor f.stack f.live
    (atFinal.keeps_code code_entry (call.code .entry))
  have finalEntrance := atFinal.append j3
  let childF := call.final_child f finalEntrance (call.final_right_bound f sum.stack finalEntrance)
  have m2 := multiply_observed (base := base) (parent := call.authority) childF rfl
  have childFCpu : childF.cpu = finalEntry base s := rfl
  rw [childFCpu] at m2
  have fromFinal : execute ScalarMul.X86_64.code (finalEntry base s) = afterFinal base s := by unfold afterFinal; rfl
  rw [fromFinal] at m2
  have output := finalEntrance.append m2
  have tail := call.entry_observed entry_sites.2.2.2.2 final.pc
    (output.keeps_code code_entry (call.code .entry)) (call.return_grants _ final.live final.stack) ret.live
  exact output.append tail

end Crypto.Ed25519.ScalarReduce.X86_64
