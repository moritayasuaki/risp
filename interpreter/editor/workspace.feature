Feature: Inspect and run unsaved risp code with deliberate access

  Scenario: Check an unsaved draft without replacing the live session
    Given a restricted session with a greeting and pending input
    When I check a draft that writes a file
    Then the review shows the write effect
    And the original session and my input are intact
    And the file is untouched
    When I change the draft
    Then the previous effects disappear immediately

  Scenario: Dismiss a check that is still in flight
    Given a restricted session with a greeting and pending input
    When I check a draft that writes a file
    And I close the review immediately
    Then the review is hidden
    And the original session and my input are intact

  Scenario: Decline a request for full access
    Given a restricted session with a greeting and pending input
    When I decline Run with Full Access
    Then the original session and my input are intact
    And the file is untouched

  Scenario: Permission belongs to one session
    Given a draft that writes a file
    When I approve Run with Full Access
    Then the full access session writes the file
    When I use ordinary Run on a different draft
    Then the file keeps its previous contents
    And the interaction shows a denial

  Scenario: Inspect the entire draft as soon as editing pauses
    Given an open document
    When I add an import and an unused file writer
    Then the overview includes the import and all possible effects
    And the file is untouched
    When I change the draft
    Then the previous effects disappear immediately
    And the new overview has no effects

  Scenario: Follow a reference and return
    Given an open document
    When I ask about whitespace
    Then I see a hint about placing the cursor
    When I jump from the greeting call
    Then the function name in its definition is selected
    When I switch Definitions to Blocks
    Then the function name in its definition is selected
    When I go back
    Then I am at the greeting call again
    And Definitions still shows Blocks
    And the effects overview is restored
    When I ask about print
    Then I see its console behavior

  Scenario: Inspect staging and change notation without running the document
    Given a restricted session with a greeting and pending input
    When I inspect a staged draft
    Then I see an intermediate definition and the residual program
    When I select a form in the staged draft
    Then each notation in Definitions keeps the selected form and the staged inspector
    And my staged draft remains intact
    And the original session and my input are intact

  Scenario: Edit in a visual notation with the effects inspector open
    Given an open document
    When I switch Definitions to Blocks
    And I add an import and an unused file writer
    Then the overview includes the import and all possible effects
    And Definitions still shows Blocks
    And the file is untouched
    When I change the draft
    Then the previous effects disappear immediately
    And the new overview has no effects
    And Definitions still shows Blocks

  Scenario: Change notation with the inspector closed
    Given an open document
    When I close the review immediately
    And I switch Definitions to Blocks
    And I send the retired view commands
    Then the review is hidden
    And Definitions still shows Blocks

  Scenario: Run an unsaved block edit and save its source
    Given an open document
    When I switch Definitions to Blocks
    And I replace the greeting literal
    When I use Restricted Run
    Then the new greeting appears in the transcript before saving
    When I save from Blocks
    Then only the greeting literal has changed on disk
    And Definitions still shows Blocks

  Scenario: Local dependencies are visible without opening files
    Given an open document
    When I request modules for a local import
    Then I see the dependency marked as blocked
    And the file is untouched

  Scenario: Stop computation after the CPU budget
    Given a draft with exponential computation
    When I use Restricted Run
    Then the transcript explains the CPU limit
    And I can run the greeting again

  Scenario: Stop excessive allocation before publishing output
    Given a draft requesting a very large string
    When I use Restricted Run
    Then the transcript explains the memory limit
    And I can run the greeting again
