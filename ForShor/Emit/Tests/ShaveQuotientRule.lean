import ForShor.ShorVerification.Submission.ShaveRuleCore

/-! The `.shave` full-run rule on the quotient-stream designs (lane Q; `PolicyTests`' guards, standalone). -/

namespace Shor.Emit.Tests.ShaveQuotientRule
open Shor Shor.ShaveRule

#guard shaveFullRun .shave .reference && shaveFullRun .shave FullRunDesign.quotientExact
#guard shaveFullRun .shave FullRunDesign.quotientCatalytic && shaveFullRun .shave FullRunDesign.quotientBandedDataCatalyticWork &&
  shaveFullRun .shave FullRunDesign.quotientFallbackDataCatalyticWork && shaveFullRun .shave FullRunDesign.quotientStep2Fallback
#guard !shaveFullRun .shave { multiplier := .quotientStream }
#guard !shaveFullRun .shave FullRunDesign.splitStep4Kicks && shaveFullRun .grow FullRunDesign.quotientCatalytic
-- a profile with any other field changed is not a profile
#guard !shaveFullRun .shave { FullRunDesign.quotientExact with step2 := some .fallback }
#guard !shaveFullRun .shave { FullRunDesign.quotientExact with step1 := some .fallback }
#guard !shaveFullRun .shave { FullRunDesign.quotientCatalytic with scratch := FullRunDesign.quotientCatalytic.data }
#guard !shaveFullRun .shave { FullRunDesign.quotientStep2Fallback with step5 := some .fallback }
-- the banded data family is printable (R:shave-qft-band, semiclassical)
#guard shaveQftBand .shave false true FullRunDesign.quotientBandedDataCatalyticWork &&
  shaveQftBand .shave false true FullRunDesign.quotientFallbackDataCatalyticWork
#guard (approxFamilies FullRunDesign.quotientBandedDataCatalyticWork).map (·.1) == ["data"]
#guard (approxFamilies FullRunDesign.quotientCatalytic).isEmpty && (approxFamilies FullRunDesign.quotientStep2Fallback).isEmpty

end Shor.Emit.Tests.ShaveQuotientRule
